import struct, ipaddress
def csum(b):
    if len(b)%2: b+=b'\0'
    s=sum(struct.unpack('!%dH'%(len(b)//2),b))
    while s>>16: s=(s&0xffff)+(s>>16)
    return (~s)&0xffff
def v4(src,dst,proto,payload):
    h=struct.pack('!BBHHHBBH4s4s',0x45,0,20+len(payload),0,0x4000,64,proto,0,ipaddress.ip_address(src).packed,ipaddress.ip_address(dst).packed)
    c=csum(h); h=h[:10]+struct.pack('!H',c)+h[12:]
    return h
def pseudo4(src,dst,proto,l): return ipaddress.ip_address(src).packed+ipaddress.ip_address(dst).packed+struct.pack('!BBH',0,proto,l)
def pseudo6(src,dst,proto,l): return ipaddress.ip_address(src).packed+ipaddress.ip_address(dst).packed+struct.pack('!IxxxB',l,proto)
def hexs(b): return ', '.join('0x%02x'%x for x in b)
# TCP SYN v4
opts=bytes([2,4,0x04,0xd8, 1,1,4,2, 1,3,3,7])
tcp=struct.pack('!HHIIBBHHH',49152,80,0x01020304,0,(5+3)<<4,0x02,65535,0,0)+opts
c=csum(pseudo4('100.64.0.2','198.51.100.7',6,len(tcp))+tcp)
tcp=tcp[:16]+struct.pack('!H',c)+tcp[18:]
p=v4('100.64.0.2','198.51.100.7',6,tcp)+tcp
print('SYN_V4', hexs(p))
# SYN-ACK v4 from peer to client with data-less, options MSS 1460 SACKP WS 2
opts=bytes([2,4,0x05,0xb4, 1,1,4,2, 1,3,3,2])
tcp=struct.pack('!HHIIBBHHH',80,49152,0xfffffff0,0x01020305,(5+3)<<4,0x12,29200,0,0)+opts
c=csum(pseudo4('198.51.100.7','100.64.0.2',6,len(tcp))+tcp)
tcp=tcp[:16]+struct.pack('!H',c)+tcp[18:]
p=v4('198.51.100.7','100.64.0.2',6,tcp)+tcp
print('SYNACK_V4', hexs(p))
# UDP v6 DNS query
dns=bytes.fromhex('123401000001000000000000076578616d706c6503636f6d0000010001')
udp=struct.pack('!HHHH',53000,53,8+len(dns),0)+dns
c=csum(pseudo6('fd00::2','2001:db8::7',17,len(udp))+udp)
udp=udp[:6]+struct.pack('!H',c)+udp[8:]
h=struct.pack('!IHBB',0x60000000,len(udp),17,64)+ipaddress.ip_address('fd00::2').packed+ipaddress.ip_address('2001:db8::7').packed
print('UDP_V6', hexs(h+udp))
# ICMPv6 echo reply from peer to client
msg=struct.pack('!BBHHH',129,0,0,0x1234,7)+bytes(range(8))
c=csum(pseudo6('2001:db8::7','fd00::2',58,len(msg))+msg)
msg=msg[:2]+struct.pack('!H',c)+msg[4:]
h=struct.pack('!IHBB',0x60000000,len(msg),58,64)+ipaddress.ip_address('2001:db8::7').packed+ipaddress.ip_address('fd00::2').packed
print('ECHO_V6', hexs(h+msg))
