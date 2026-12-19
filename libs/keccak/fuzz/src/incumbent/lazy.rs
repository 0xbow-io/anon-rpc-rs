#[expect(
    clippy::too_many_lines,
    reason = "24 rounds unrolled, each with its own rotation amounts"
)]
#[inline(never)]
pub(super) fn keccak_f1600(state: &mut [u64; 25]) {
    let [
        mut a0,
        mut a1,
        mut a2,
        mut a3,
        mut a4,
        mut a5,
        mut a6,
        mut a7,
        mut a8,
        mut a9,
        mut a10,
        mut a11,
        mut a12,
        mut a13,
        mut a14,
        mut a15,
        mut a16,
        mut a17,
        mut a18,
        mut a19,
        mut a20,
        mut a21,
        mut a22,
        mut a23,
        mut a24,
    ] = *state;
    let c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
    let c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
    let c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
    let c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
    let c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;
    let d0 = c4 ^ c1.rotate_right(63);
    let d1 = c0 ^ c2.rotate_right(63);
    let d2 = c1 ^ c3.rotate_right(63);
    let d3 = c2 ^ c4.rotate_right(63);
    let d4 = c3 ^ c0.rotate_right(63);
    let b0 = a0 ^ d0;
    let b1 = a6 ^ d1;
    let b2 = a12 ^ d2;
    let b3 = a18 ^ d3;
    let b4 = a24 ^ d4;
    let n0 = b0 ^ (b2 & !b1.rotate_right(63)).rotate_right(21);
    let n1 = b1 ^ (b3 & !b2.rotate_right(42)).rotate_right(23);
    let n2 = b2 ^ (b4 & !b3.rotate_right(57)).rotate_right(29);
    let n3 = b3 ^ (b0 & !b4.rotate_right(50)).rotate_right(21);
    let n4 = b4 ^ (b1 & !b0.rotate_right(44)).rotate_right(34);
    let b5 = a3 ^ d3;
    let b6 = a9 ^ d4;
    let b7 = a10 ^ d0;
    let b8 = a16 ^ d1;
    let b9 = a22 ^ d2;
    let n5 = b5 ^ (b7 & !b6.rotate_right(47)).rotate_right(25);
    let n6 = b6 ^ (b8 & !b7.rotate_right(42)).rotate_right(39);
    let n7 = b7 ^ (b9 & !b8.rotate_right(16)).rotate_right(6);
    let n8 = b8 ^ (b5 & !b9.rotate_right(31)).rotate_right(17);
    let n9 = b9 ^ (b6 & !b5.rotate_right(56)).rotate_right(41);
    let b10 = a1 ^ d1;
    let b11 = a7 ^ d2;
    let b12 = a13 ^ d3;
    let b13 = a19 ^ d4;
    let b14 = a20 ^ d0;
    let n10 = b10 ^ (b12 & !b11.rotate_right(19)).rotate_right(40);
    let n11 = b11 ^ (b13 & !b12.rotate_right(47)).rotate_right(62);
    let n12 = b12 ^ (b14 & !b13.rotate_right(10)).rotate_right(7);
    let n13 = b13 ^ (b10 & !b14.rotate_right(47)).rotate_right(7);
    let n14 = b14 ^ (b11 & !b10.rotate_right(5)).rotate_right(12);
    let b15 = a4 ^ d4;
    let b16 = a5 ^ d0;
    let b17 = a11 ^ d1;
    let b18 = a17 ^ d2;
    let b19 = a23 ^ d3;
    let n15 = b15 ^ (b17 & !b16.rotate_right(38)).rotate_right(17);
    let n16 = b16 ^ (b18 & !b17.rotate_right(5)).rotate_right(21);
    let n17 = b17 ^ (b19 & !b18.rotate_right(41)).rotate_right(18);
    let n18 = b18 ^ (b15 & !b19.rotate_right(35)).rotate_right(52);
    let n19 = b19 ^ (b16 & !b15.rotate_right(9)).rotate_right(20);
    let b20 = a2 ^ d2;
    let b21 = a8 ^ d3;
    let b22 = a14 ^ d4;
    let b23 = a15 ^ d0;
    let b24 = a21 ^ d1;
    let n20 = b20 ^ (b22 & !b21.rotate_right(48)).rotate_right(23);
    let n21 = b21 ^ (b23 & !b22.rotate_right(2)).rotate_right(14);
    let n22 = b22 ^ (b24 & !b23.rotate_right(25)).rotate_right(37);
    let n23 = b23 ^ (b20 & !b24.rotate_right(60)).rotate_right(43);
    let n24 = b24 ^ (b21 & !b20.rotate_right(57)).rotate_right(11);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x0000_0000_0000_0001;
    let c0 = a0
        ^ a5.rotate_right(36)
        ^ a10.rotate_right(63)
        ^ a15.rotate_right(37)
        ^ a20.rotate_right(2);
    let c1 = a1
        ^ a6.rotate_right(24)
        ^ a11.rotate_right(38)
        ^ a16.rotate_right(8)
        ^ a21.rotate_right(53);
    let c2 = a2
        ^ a7.rotate_right(40)
        ^ a12.rotate_right(18)
        ^ a17.rotate_right(33)
        ^ a22.rotate_right(4);
    let c3 = a3
        ^ a8.rotate_right(40)
        ^ a13.rotate_right(13)
        ^ a18.rotate_right(6)
        ^ a23.rotate_right(44);
    let c4 = a4
        ^ a9.rotate_right(17)
        ^ a14.rotate_right(60)
        ^ a19.rotate_right(22)
        ^ a24.rotate_right(12);
    let d0 = c4 ^ c1.rotate_right(33);
    let d1 = c0 ^ c2.rotate_right(20);
    let d2 = c1 ^ c3.rotate_right(22);
    let d3 = c2 ^ c4.rotate_right(28);
    let d4 = c3 ^ c0.rotate_right(20);
    let b0 = a0 ^ d0.rotate_right(50);
    let b1 = a6 ^ d1.rotate_right(20);
    let b2 = a12 ^ d2.rotate_right(45);
    let b3 = a18 ^ d3.rotate_right(36);
    let b4 = a24 ^ d4.rotate_right(45);
    let n0 = b0 ^ (b2 & !b1.rotate_right(4)).rotate_right(60);
    let n1 = b1 ^ (b3 & !b2.rotate_right(32)).rotate_right(28);
    let n2 = b2 ^ (b4 & !b3.rotate_right(44)).rotate_right(52);
    let n3 = b3 ^ (b0 & !b4.rotate_right(48)).rotate_right(36);
    let n4 = b4 ^ (b1 & !b0).rotate_right(16);
    let b5 = a3 ^ d3.rotate_right(42);
    let b6 = a9 ^ d4.rotate_right(40);
    let b7 = a10 ^ d0.rotate_right(51);
    let b8 = a16 ^ d1.rotate_right(36);
    let b9 = a22 ^ d2.rotate_right(59);
    let n5 = b5 ^ (b7 & !b6.rotate_right(51)).rotate_right(45);
    let n6 = b6 ^ (b8 & !b7.rotate_right(13));
    let n7 = b7 ^ (b9 & !b8.rotate_right(19)).rotate_right(32);
    let n8 = b8 ^ (b5 & !b9.rotate_right(13)).rotate_right(32);
    let n9 = b9 ^ (b6 & !b5.rotate_right(32)).rotate_right(19);
    let b10 = a1 ^ d1.rotate_right(44);
    let b11 = a7 ^ d2.rotate_right(23);
    let b12 = a13 ^ d3.rotate_right(29);
    let b13 = a19 ^ d4.rotate_right(35);
    let b14 = a20 ^ d0.rotate_right(48);
    let n10 = b10 ^ (b12 & !b11.rotate_right(24)).rotate_right(12);
    let n11 = b11 ^ (b13 & !b12.rotate_right(31)).rotate_right(9);
    let n12 = b12 ^ (b14 & !b13.rotate_right(16)).rotate_right(17);
    let n13 = b13 ^ (b10 & !b14.rotate_right(29)).rotate_right(19);
    let n14 = b14 ^ (b11 & !b10.rotate_right(28)).rotate_right(7);
    let b15 = a4 ^ d4.rotate_right(57);
    let b16 = a5 ^ d0.rotate_right(14);
    let b17 = a11 ^ d1.rotate_right(6);
    let b18 = a17 ^ d2.rotate_right(30);
    let b19 = a23 ^ d3.rotate_right(62);
    let n15 = b15 ^ (b17 & !b16.rotate_right(16)).rotate_right(25);
    let n16 = b16 ^ (b18 & !b17.rotate_right(9)).rotate_right(39);
    let n17 = b17 ^ (b19 & !b18.rotate_right(8)).rotate_right(47);
    let n18 = b18 ^ (b15 & !b19.rotate_right(8)).rotate_right(48);
    let n19 = b19 ^ (b16 & !b15.rotate_right(23)).rotate_right(33);
    let b20 = a2 ^ d2.rotate_right(63);
    let b21 = a8 ^ d3.rotate_right(2);
    let b22 = a14 ^ d4.rotate_right(61);
    let b23 = a15 ^ d0.rotate_right(13);
    let b24 = a21 ^ d1.rotate_right(55);
    let n20 = b20 ^ (b22 & !b21.rotate_right(21)).rotate_right(48);
    let n21 = b21 ^ (b23 & !b22.rotate_right(11)).rotate_right(32);
    let n22 = b22 ^ (b24 & !b23.rotate_right(53));
    let n23 = b23 ^ (b20 & !b24.rotate_right(48)).rotate_right(27);
    let n24 = b24 ^ (b21 & !b20.rotate_right(59)).rotate_right(21);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x0000_0000_0000_8082;
    let c0 = a0
        ^ a5.rotate_right(15)
        ^ a10.rotate_right(19)
        ^ a15.rotate_right(23)
        ^ a20.rotate_right(23);
    let c1 = a1 ^ a6.rotate_right(47) ^ a11.rotate_right(55) ^ a16 ^ a21.rotate_right(28);
    let c2 = a2 ^ a7 ^ a12.rotate_right(35) ^ a17.rotate_right(52) ^ a22.rotate_right(11);
    let c3 = a3
        ^ a8.rotate_right(19)
        ^ a13.rotate_right(36)
        ^ a18.rotate_right(11)
        ^ a23.rotate_right(32);
    let c4 = a4 ^ a9.rotate_right(44) ^ a14 ^ a19.rotate_right(47) ^ a24.rotate_right(23);
    let d0 = c4 ^ c1.rotate_right(15);
    let d1 = c0 ^ c2.rotate_right(59);
    let d2 = c1 ^ c3.rotate_right(27);
    let d3 = c2 ^ c4.rotate_right(51);
    let d4 = c3 ^ c0.rotate_right(35);
    let b0 = a0 ^ d0.rotate_right(48);
    let b1 = a6 ^ d1.rotate_right(17);
    let b2 = a12 ^ d2.rotate_right(33);
    let b3 = a18 ^ d3.rotate_right(21);
    let b4 = a24 ^ d4.rotate_right(21);
    let n0 = b0 ^ (b2 & !b1.rotate_right(15)).rotate_right(52);
    let n1 = b1 ^ (b3 & !b2.rotate_right(34)).rotate_right(15);
    let n2 = b2 ^ (b4 & !b3.rotate_right(25)).rotate_right(5);
    let n3 = b3 ^ (b0 & !b4.rotate_right(57)).rotate_right(46);
    let n4 = b4 ^ (b1 & !b0.rotate_right(61)).rotate_right(10);
    let b5 = a3 ^ d3.rotate_right(32);
    let b6 = a9 ^ d4;
    let b7 = a10 ^ d0.rotate_right(29);
    let b8 = a16 ^ d1;
    let b9 = a22 ^ d2.rotate_right(57);
    let n5 = b5 ^ (b7 & !b6.rotate_right(56)).rotate_right(16);
    let n6 = b6 ^ (b8 & !b7.rotate_right(61)).rotate_right(11);
    let n7 = b7 ^ (b9 & !b8.rotate_right(9)).rotate_right(58);
    let n8 = b8 ^ (b5 & !b9.rotate_right(10)).rotate_right(45);
    let n9 = b9 ^ (b6 & !b5.rotate_right(56)).rotate_right(62);
    let b10 = a1 ^ d1;
    let b11 = a7 ^ d2.rotate_right(4);
    let b12 = a13 ^ d3.rotate_right(60);
    let b13 = a19 ^ d4.rotate_right(61);
    let b14 = a20 ^ d0.rotate_right(25);
    let n10 = b10 ^ (b12 & !b11.rotate_right(15)).rotate_right(40);
    let n11 = b11 ^ (b13 & !b12.rotate_right(16)).rotate_right(33);
    let n12 = b12 ^ (b14 & !b13.rotate_right(18)).rotate_right(30);
    let n13 = b13 ^ (b10 & !b14.rotate_right(6)).rotate_right(40);
    let n14 = b14 ^ (b11 & !b10.rotate_right(9)).rotate_right(49);
    let b15 = a4 ^ d4.rotate_right(44);
    let b16 = a5 ^ d0.rotate_right(33);
    let b17 = a11 ^ d1.rotate_right(9);
    let b18 = a17 ^ d2.rotate_right(16);
    let b19 = a23 ^ d3;
    let n15 = b15 ^ (b17 & !b16.rotate_right(62)).rotate_right(24);
    let n16 = b16 ^ (b18 & !b17.rotate_right(12)).rotate_right(54);
    let n17 = b17 ^ (b19 & !b18.rotate_right(29)).rotate_right(23);
    let n18 = b18 ^ (b15 & !b19.rotate_right(47)).rotate_right(52);
    let n19 = b19 ^ (b16 & !b15.rotate_right(42)).rotate_right(39);
    let b20 = a2 ^ d2.rotate_right(4);
    let b21 = a8 ^ d3.rotate_right(13);
    let b22 = a14 ^ d4.rotate_right(44);
    let b23 = a15 ^ d0.rotate_right(25);
    let b24 = a21 ^ d1.rotate_right(36);
    let n20 = b20 ^ (b22 & !b21.rotate_right(47)).rotate_right(11);
    let n21 = b21 ^ (b23 & !b22.rotate_right(27)).rotate_right(54);
    let n22 = b22 ^ (b24 & !b23.rotate_right(20)).rotate_right(17);
    let n23 = b23 ^ (b20 & !b24.rotate_right(28)).rotate_right(16);
    let n24 = b24 ^ (b21 & !b20.rotate_right(6)).rotate_right(30);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x8000_0000_0000_808a;
    let c0 = a0 ^ a5 ^ a10.rotate_right(63) ^ a15.rotate_right(21) ^ a20.rotate_right(62);
    let c1 = a1
        ^ a6.rotate_right(5)
        ^ a11.rotate_right(51)
        ^ a16.rotate_right(40)
        ^ a21.rotate_right(53);
    let c2 = a2
        ^ a7.rotate_right(28)
        ^ a12.rotate_right(51)
        ^ a17.rotate_right(57)
        ^ a22.rotate_right(21);
    let c3 =
        a3 ^ a8.rotate_right(1) ^ a13.rotate_right(5) ^ a18.rotate_right(15) ^ a23.rotate_right(28);
    let c4 = a4
        ^ a9.rotate_right(17)
        ^ a14.rotate_right(12)
        ^ a19.rotate_right(11)
        ^ a24.rotate_right(33);
    let d0 = c4 ^ c1.rotate_right(9);
    let d1 = c0 ^ c2.rotate_right(51);
    let d2 = c1 ^ c3.rotate_right(14);
    let d3 = c2 ^ c4.rotate_right(4);
    let d4 = c3 ^ c0.rotate_right(45);
    let b0 = a0 ^ d0.rotate_right(57);
    let b1 = a6 ^ d1.rotate_right(56);
    let b2 = a12 ^ d2.rotate_right(28);
    let b3 = a18 ^ d3.rotate_right(19);
    let b4 = a24 ^ d4.rotate_right(56);
    let n0 = b0 ^ (b2 & !b1.rotate_right(32)).rotate_right(60);
    let n1 = b1 ^ (b3 & !b2.rotate_right(48)).rotate_right(48);
    let n2 = b2 ^ (b4 & !b3).rotate_right(16);
    let n3 = b3 ^ (b0 & !b4.rotate_right(12)).rotate_right(52);
    let n4 = b4 ^ (b1 & !b0.rotate_right(36)).rotate_right(16);
    let b5 = a3 ^ d3.rotate_right(34);
    let b6 = a9 ^ d4.rotate_right(8);
    let b7 = a10 ^ d0.rotate_right(58);
    let b8 = a16 ^ d1.rotate_right(21);
    let b9 = a22 ^ d2.rotate_right(58);
    let n5 = b5 ^ (b7 & !b6.rotate_right(58)).rotate_right(6);
    let n6 = b6 ^ (b8 & !b7.rotate_right(62)).rotate_right(8);
    let n7 = b7 ^ (b9 & !b8.rotate_right(50)).rotate_right(16);
    let n8 = b8 ^ (b5 & !b9.rotate_right(22)).rotate_right(56);
    let n9 = b9 ^ (b6 & !b5).rotate_right(42);
    let b10 = a1 ^ d1.rotate_right(61);
    let b11 = a7 ^ d2.rotate_right(51);
    let b12 = a13 ^ d3.rotate_right(29);
    let b13 = a19 ^ d4.rotate_right(14);
    let b14 = a20 ^ d0.rotate_right(59);
    let n10 = b10 ^ (b12 & !b11.rotate_right(12)).rotate_right(60);
    let n11 = b11 ^ (b13 & !b12.rotate_right(2)).rotate_right(50);
    let n12 = b12 ^ (b14 & !b13.rotate_right(16)).rotate_right(46);
    let n13 = b13 ^ (b10 & !b14.rotate_right(42)).rotate_right(6);
    let n14 = b14 ^ (b11 & !b10.rotate_right(56)).rotate_right(30);
    let b15 = a4 ^ d4.rotate_right(25);
    let b16 = a5 ^ d0.rotate_right(57);
    let b17 = a11 ^ d1.rotate_right(10);
    let b18 = a17 ^ d2.rotate_right(22);
    let b19 = a23 ^ d3.rotate_right(6);
    let n15 = b15 ^ (b17 & !b16.rotate_right(48)).rotate_right(14);
    let n16 = b16 ^ (b18 & !b17.rotate_right(14)).rotate_right(2);
    let n17 = b17 ^ (b19 & !b18.rotate_right(40)).rotate_right(10);
    let n18 = b18 ^ (b15 & !b19.rotate_right(24));
    let n19 = b19 ^ (b16 & !b15.rotate_right(2)).rotate_right(38);
    let b20 = a2 ^ d2.rotate_right(15);
    let b21 = a8 ^ d3.rotate_right(33);
    let b22 = a14 ^ d4.rotate_right(13);
    let b23 = a15 ^ d0.rotate_right(36);
    let b24 = a21 ^ d1.rotate_right(8);
    let n20 = b20 ^ (b22 & !b21.rotate_right(62)).rotate_right(40);
    let n21 = b21 ^ (b23 & !b22.rotate_right(50)).rotate_right(16);
    let n22 = b22 ^ (b24 & !b23.rotate_right(54)).rotate_right(24);
    let n23 = b23 ^ (b20 & !b24).rotate_right(10);
    let n24 = b24 ^ (b21 & !b20.rotate_right(26)).rotate_right(38);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x8000_0000_8000_8000;
    let c0 = a0
        ^ a5.rotate_right(54)
        ^ a10.rotate_right(2)
        ^ a15.rotate_right(30)
        ^ a20.rotate_right(54);
    let c1 = a1 ^ a6.rotate_right(26) ^ a11.rotate_right(46) ^ a16 ^ a21;
    let c2 = a2 ^ a7 ^ a12.rotate_right(2) ^ a17.rotate_right(48) ^ a22.rotate_right(34);
    let c3 = a3
        ^ a8.rotate_right(50)
        ^ a13.rotate_right(48)
        ^ a18.rotate_right(18)
        ^ a23.rotate_right(32);
    let c4 = a4 ^ a9 ^ a14.rotate_right(32) ^ a19.rotate_right(42) ^ a24.rotate_right(42);
    let d0 = c4 ^ c1.rotate_right(15);
    let d1 = c0 ^ c2.rotate_right(59);
    let d2 = c1 ^ c3.rotate_right(47);
    let d3 = c2 ^ c4.rotate_right(15);
    let d4 = c3 ^ c0.rotate_right(51);
    let b0 = a0 ^ d0.rotate_right(12);
    let b1 = a6 ^ d1.rotate_right(10);
    let b2 = a12 ^ d2.rotate_right(30);
    let b3 = a18 ^ d3.rotate_right(30);
    let b4 = a24 ^ d4.rotate_right(22);
    let n0 = b0 ^ (b2 & !b1.rotate_right(55)).rotate_right(19);
    let n1 = b1 ^ (b3 & !b2.rotate_right(10)).rotate_right(63);
    let n2 = b2 ^ (b4 & !b3.rotate_right(33)).rotate_right(21);
    let n3 = b3 ^ (b0 & !b4.rotate_right(40)).rotate_right(55);
    let n4 = b4 ^ (b1 & !b0.rotate_right(54)).rotate_right(34);
    let b5 = a3 ^ d3.rotate_right(48);
    let b6 = a9 ^ d4;
    let b7 = a10 ^ d0.rotate_right(10);
    let b8 = a16 ^ d1.rotate_right(36);
    let b9 = a22 ^ d2.rotate_right(62);
    let n5 = b5 ^ (b7 & !b6.rotate_right(57)).rotate_right(15);
    let n6 = b6 ^ (b8 & !b7.rotate_right(16)).rotate_right(55);
    let n7 = b7 ^ (b9 & !b8.rotate_right(14)).rotate_right(34);
    let n8 = b8 ^ (b5 & !b9.rotate_right(49)).rotate_right(1);
    let n9 = b9 ^ (b6 & !b5.rotate_right(56)).rotate_right(23);
    let b10 = a1 ^ d1.rotate_right(36);
    let b11 = a7 ^ d2.rotate_right(32);
    let b12 = a13 ^ d3;
    let b13 = a19 ^ d4.rotate_right(22);
    let b14 = a20 ^ d0.rotate_right(22);
    let n10 = b10 ^ (b12 & !b11.rotate_right(19)).rotate_right(8);
    let n11 = b11 ^ (b13 & !b12.rotate_right(53)).rotate_right(56);
    let n12 = b12 ^ (b14 & !b13.rotate_right(10)).rotate_right(1);
    let n13 = b13 ^ (b10 & !b14.rotate_right(9)).rotate_right(45);
    let n14 = b14 ^ (b11 & !b10.rotate_right(37)).rotate_right(18);
    let b15 = a4 ^ d4;
    let b16 = a5 ^ d0.rotate_right(22);
    let b17 = a11 ^ d1.rotate_right(54);
    let b18 = a17 ^ d2.rotate_right(48);
    let b19 = a23 ^ d3.rotate_right(16);
    let n15 = b15 ^ (b17 & !b16.rotate_right(18)).rotate_right(15);
    let n16 = b16 ^ (b18 & !b17.rotate_right(35)).rotate_right(11);
    let n17 = b17 ^ (b19 & !b18.rotate_right(41)).rotate_right(52);
    let n18 = b18 ^ (b15 & !b19.rotate_right(3)).rotate_right(20);
    let n19 = b19 ^ (b16 & !b15.rotate_right(31)).rotate_right(30);
    let b20 = a2 ^ d2.rotate_right(32);
    let b21 = a8 ^ d3.rotate_right(62);
    let b22 = a14 ^ d4.rotate_right(32);
    let b23 = a15 ^ d0.rotate_right(46);
    let b24 = a21 ^ d1.rotate_right(36);
    let n20 = b20 ^ (b22 & !b21.rotate_right(2)).rotate_right(7);
    let n21 = b21 ^ (b23 & !b22.rotate_right(16)).rotate_right(46);
    let n22 = b22 ^ (b24 & !b23.rotate_right(27)).rotate_right(21);
    let n23 = b23 ^ (b20 & !b24.rotate_right(28)).rotate_right(9);
    let n24 = b24 ^ (b21 & !b20.rotate_right(55)).rotate_right(45);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x0000_0000_0000_808b;
    let c0 = a0
        ^ a5.rotate_right(48)
        ^ a10.rotate_right(27)
        ^ a15.rotate_right(49)
        ^ a20.rotate_right(62);
    let c1 = a1
        ^ a6.rotate_right(46)
        ^ a11.rotate_right(44)
        ^ a16.rotate_right(8)
        ^ a21.rotate_right(61);
    let c2 = a2
        ^ a7.rotate_right(44)
        ^ a12.rotate_right(16)
        ^ a17.rotate_right(45)
        ^ a22.rotate_right(50);
    let c3 = a3
        ^ a8.rotate_right(38)
        ^ a13.rotate_right(37)
        ^ a18.rotate_right(20)
        ^ a23.rotate_right(44);
    let c4 = a4
        ^ a9.rotate_right(57)
        ^ a14.rotate_right(60)
        ^ a19.rotate_right(12)
        ^ a24.rotate_right(50);
    let d0 = c4 ^ c1.rotate_right(33);
    let d1 = c0 ^ c2.rotate_right(18);
    let d2 = c1 ^ c3.rotate_right(62);
    let d3 = c2 ^ c4.rotate_right(20);
    let d4 = c3 ^ c0.rotate_right(54);
    let b0 = a0 ^ d0.rotate_right(40);
    let b1 = a6 ^ d1.rotate_right(8);
    let b2 = a12 ^ d2.rotate_right(39);
    let b3 = a18 ^ d3.rotate_right(54);
    let b4 = a24 ^ d4.rotate_right(47);
    let n0 = b0 ^ (b2 & !b1.rotate_right(20)).rotate_right(56);
    let n1 = b1 ^ (b3 & !b2.rotate_right(48)).rotate_right(60);
    let n2 = b2 ^ (b4 & !b3.rotate_right(60)).rotate_right(20);
    let n3 = b3 ^ (b0 & !b4.rotate_right(12)).rotate_right(56);
    let n4 = b4 ^ (b1 & !b0.rotate_right(52));
    let b5 = a3 ^ d3.rotate_right(10);
    let b6 = a9 ^ d4.rotate_right(40);
    let b7 = a10 ^ d0.rotate_right(13);
    let b8 = a16 ^ d1.rotate_right(46);
    let b9 = a22 ^ d2.rotate_right(5);
    let n5 = b5 ^ (b7 & !b6.rotate_right(53)).rotate_right(43);
    let n6 = b6 ^ (b8 & !b7.rotate_right(51)).rotate_right(24);
    let n7 = b7 ^ (b9 & !b8.rotate_right(29)).rotate_right(48);
    let n8 = b8 ^ (b5 & !b9.rotate_right(27)).rotate_right(8);
    let n9 = b9 ^ (b6 & !b5.rotate_right(32)).rotate_right(5);
    let b10 = a1 ^ d1.rotate_right(54);
    let b11 = a7 ^ d2.rotate_right(11);
    let b12 = a13 ^ d3.rotate_right(37);
    let b13 = a19 ^ d4.rotate_right(21);
    let b14 = a20 ^ d0.rotate_right(42);
    let n10 = b10 ^ (b12 & !b11.rotate_right(36)).rotate_right(12);
    let n11 = b11 ^ (b13 & !b12.rotate_right(41)).rotate_right(51);
    let n12 = b12 ^ (b14 & !b13).rotate_right(23);
    let n13 = b13 ^ (b10 & !b14.rotate_right(35)).rotate_right(29);
    let n14 = b14 ^ (b11 & !b10.rotate_right(16)).rotate_right(13);
    let b15 = a4 ^ d4.rotate_right(33);
    let b16 = a5 ^ d0.rotate_right(56);
    let b17 = a11 ^ d1.rotate_right(10);
    let b18 = a17 ^ d2.rotate_right(10);
    let b19 = a23 ^ d3.rotate_right(30);
    let n15 = b15 ^ (b17 & !b16.rotate_right(32)).rotate_right(31);
    let n16 = b16 ^ (b18 & !b17.rotate_right(59)).rotate_right(37);
    let n17 = b17 ^ (b19 & !b18.rotate_right(52)).rotate_right(17);
    let n18 = b18 ^ (b15 & !b19.rotate_right(48)).rotate_right(28);
    let n19 = b19 ^ (b16 & !b15.rotate_right(1)).rotate_right(15);
    let b20 = a2 ^ d2.rotate_right(55);
    let b21 = a8 ^ d3.rotate_right(36);
    let b22 = a14 ^ d4.rotate_right(37);
    let b23 = a15 ^ d0.rotate_right(55);
    let b24 = a21 ^ d1.rotate_right(57);
    let n20 = b20 ^ (b22 & !b21.rotate_right(59)).rotate_right(40);
    let n21 = b21 ^ (b23 & !b22.rotate_right(53)).rotate_right(16);
    let n22 = b22 ^ (b24 & !b23.rotate_right(3)).rotate_right(8);
    let n23 = b23 ^ (b20 & !b24.rotate_right(48)).rotate_right(13);
    let n24 = b24 ^ (b21 & !b20.rotate_right(29)).rotate_right(51);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x0000_0000_8000_0001;
    let c0 = a0
        ^ a5.rotate_right(45)
        ^ a10.rotate_right(9)
        ^ a15.rotate_right(13)
        ^ a20.rotate_right(21);
    let c1 = a1 ^ a6.rotate_right(1) ^ a11.rotate_right(45) ^ a16 ^ a21.rotate_right(44);
    let c2 = a2
        ^ a7.rotate_right(32)
        ^ a12.rotate_right(29)
        ^ a17.rotate_right(52)
        ^ a22.rotate_right(5);
    let c3 = a3 ^ a8.rotate_right(29) ^ a13.rotate_right(36) ^ a18.rotate_right(41) ^ a23;
    let c4 = a4
        ^ a9.rotate_right(60)
        ^ a14.rotate_right(32)
        ^ a19.rotate_right(49)
        ^ a24.rotate_right(57);
    let d0 = c4 ^ c1.rotate_right(63);
    let d1 = c0 ^ c2.rotate_right(55);
    let d2 = c1 ^ c3.rotate_right(59);
    let d3 = c2 ^ c4.rotate_right(19);
    let d4 = c3 ^ c0.rotate_right(55);
    let b0 = a0 ^ d0.rotate_right(12);
    let b1 = a6 ^ d1.rotate_right(51);
    let b2 = a12 ^ d2.rotate_right(55);
    let b3 = a18 ^ d3.rotate_right(7);
    let b4 = a24 ^ d4.rotate_right(3);
    let n0 = b0 ^ (b2 & !b1.rotate_right(55)).rotate_right(42);
    let n1 = b1 ^ (b3 & !b2.rotate_right(14)).rotate_right(59);
    let n2 = b2 ^ (b4 & !b3.rotate_right(37)).rotate_right(13);
    let n3 = b3 ^ (b0 & !b4.rotate_right(55)).rotate_right(36);
    let n4 = b4 ^ (b1 & !b0.rotate_right(31)).rotate_right(42);
    let b5 = a3 ^ d3.rotate_right(48);
    let b6 = a9 ^ d4;
    let b7 = a10 ^ d0.rotate_right(3);
    let b8 = a16 ^ d1.rotate_right(52);
    let b9 = a22 ^ d2.rotate_right(15);
    let n5 = b5 ^ (b7 & !b6.rotate_right(46)).rotate_right(26);
    let n6 = b6 ^ (b8 & !b7.rotate_right(39)).rotate_right(43);
    let n7 = b7 ^ (b9 & !b8.rotate_right(31)).rotate_right(58);
    let n8 = b8 ^ (b5 & !b9.rotate_right(20)).rotate_right(13);
    let n9 = b9 ^ (b6 & !b5.rotate_right(56)).rotate_right(52);
    let b10 = a1 ^ d1.rotate_right(52);
    let b11 = a7 ^ d2.rotate_right(52);
    let b12 = a13 ^ d3.rotate_right(12);
    let b13 = a19 ^ d4.rotate_right(11);
    let b14 = a20 ^ d0.rotate_right(55);
    let n10 = b10 ^ (b12 & !b11.rotate_right(63)).rotate_right(8);
    let n11 = b11 ^ (b13 & !b12.rotate_right(30)).rotate_right(35);
    let n12 = b12 ^ (b14 & !b13.rotate_right(50)).rotate_right(48);
    let n13 = b13 ^ (b10 & !b14.rotate_right(56)).rotate_right(22);
    let n14 = b14 ^ (b11 & !b10.rotate_right(57)).rotate_right(15);
    let b15 = a4 ^ d4.rotate_right(60);
    let b16 = a5 ^ d0.rotate_right(31);
    let b17 = a11 ^ d1.rotate_right(7);
    let b18 = a17 ^ d2.rotate_right(32);
    let b19 = a23 ^ d3.rotate_right(48);
    let n15 = b15 ^ (b17 & !b16.rotate_right(26)).rotate_right(62);
    let n16 = b16 ^ (b18 & !b17.rotate_right(18)).rotate_right(20);
    let n17 = b17 ^ (b19 & !b18.rotate_right(13)).rotate_right(33);
    let n18 = b18 ^ (b15 & !b19.rotate_right(31)).rotate_right(20);
    let n19 = b19 ^ (b16 & !b15.rotate_right(40)).rotate_right(57);
    let b20 = a2 ^ d2.rotate_right(20);
    let b21 = a8 ^ d3.rotate_right(19);
    let b22 = a14 ^ d4.rotate_right(28);
    let b23 = a15 ^ d0.rotate_right(63);
    let b24 = a21 ^ d1.rotate_right(8);
    let n20 = b20 ^ (b22 & !b21.rotate_right(41)).rotate_right(11);
    let n21 = b21 ^ (b23 & !b22.rotate_right(33)).rotate_right(54);
    let n22 = b22 ^ (b24 & !b23.rotate_right(46)).rotate_right(49);
    let n23 = b23 ^ (b20 & !b24.rotate_right(60)).rotate_right(22);
    let n24 = b24 ^ (b21 & !b20.rotate_right(12)).rotate_right(56);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x8000_0000_8000_8081;
    let c0 = a0
        ^ a5.rotate_right(44)
        ^ a10.rotate_right(11)
        ^ a15.rotate_right(49)
        ^ a20.rotate_right(58);
    let c1 = a1
        ^ a6.rotate_right(19)
        ^ a11.rotate_right(49)
        ^ a16.rotate_right(40)
        ^ a21.rotate_right(13);
    let c2 = a2
        ^ a7.rotate_right(28)
        ^ a12.rotate_right(41)
        ^ a17.rotate_right(5)
        ^ a22.rotate_right(27);
    let c3 =
        a3 ^ a8.rotate_right(3) ^ a13.rotate_right(25) ^ a18.rotate_right(1) ^ a23.rotate_right(8);
    let c4 = a4
        ^ a9.rotate_right(9)
        ^ a14.rotate_right(12)
        ^ a19.rotate_right(25)
        ^ a24.rotate_right(63);
    let d0 = c4 ^ c1.rotate_right(41);
    let d1 = c0 ^ c2.rotate_right(41);
    let d2 = c1 ^ c3.rotate_right(58);
    let d3 = c2 ^ c4.rotate_right(12);
    let d4 = c3 ^ c0.rotate_right(35);
    let b0 = a0 ^ d0.rotate_right(55);
    let b1 = a6 ^ d1.rotate_right(12);
    let b2 = a12 ^ d2.rotate_right(14);
    let b3 = a18 ^ d3.rotate_right(13);
    let b4 = a24 ^ d4.rotate_right(38);
    let n0 = b0 ^ (b2 & !b1.rotate_right(32)).rotate_right(40);
    let n1 = b1 ^ (b3 & !b2.rotate_right(32));
    let n2 = b2 ^ (b4 & !b3.rotate_right(32));
    let n3 = b3 ^ (b0 & !b4.rotate_right(40)).rotate_right(56);
    let n4 = b4 ^ (b1 & !b0.rotate_right(56)).rotate_right(32);
    let b5 = a3 ^ d3.rotate_right(14);
    let b6 = a9 ^ d4.rotate_right(28);
    let b7 = a10 ^ d0.rotate_right(44);
    let b8 = a16 ^ d1.rotate_right(55);
    let b9 = a22 ^ d2.rotate_right(28);
    let n5 = b5 ^ (b7 & !b6.rotate_right(36)).rotate_right(8);
    let n6 = b6 ^ (b8 & !b7.rotate_right(44)).rotate_right(48);
    let n7 = b7 ^ (b9 & !b8.rotate_right(20));
    let n8 = b8 ^ (b5 & !b9.rotate_right(8)).rotate_right(36);
    let n9 = b9 ^ (b6 & !b5.rotate_right(20)).rotate_right(36);
    let b10 = a1 ^ d1.rotate_right(31);
    let b11 = a7 ^ d2.rotate_right(27);
    let b12 = a13 ^ d3.rotate_right(53);
    let b13 = a19 ^ d4.rotate_right(12);
    let b14 = a20 ^ d0.rotate_right(61);
    let n10 = b10 ^ (b12 & !b11.rotate_right(36)).rotate_right(60);
    let n11 = b11 ^ (b13 & !b12.rotate_right(20)).rotate_right(8);
    let n12 = b12 ^ (b14 & !b13.rotate_right(32)).rotate_right(12);
    let n13 = b13 ^ (b10 & !b14.rotate_right(8)).rotate_right(24);
    let n14 = b14 ^ (b11 & !b10.rotate_right(32)).rotate_right(24);
    let b15 = a4 ^ d4.rotate_right(37);
    let b16 = a5 ^ d0.rotate_right(11);
    let b17 = a11 ^ d1.rotate_right(46);
    let b18 = a17 ^ d2.rotate_right(50);
    let b19 = a23 ^ d3.rotate_right(6);
    let n15 = b15 ^ (b17 & !b16).rotate_right(44);
    let n16 = b16 ^ (b18 & !b17.rotate_right(40)).rotate_right(24);
    let n17 = b17 ^ (b19 & !b18.rotate_right(52)).rotate_right(36);
    let n18 = b18 ^ (b15 & !b19.rotate_right(16)).rotate_right(60);
    let n19 = b19 ^ (b16 & !b15.rotate_right(20)).rotate_right(28);
    let b20 = a2 ^ d2.rotate_right(55);
    let b21 = a8 ^ d3.rotate_right(11);
    let b22 = a14 ^ d4.rotate_right(25);
    let b23 = a15 ^ d0.rotate_right(6);
    let b24 = a21 ^ d1.rotate_right(18);
    let n20 = b20 ^ (b22 & !b21.rotate_right(12)).rotate_right(48);
    let n21 = b21 ^ (b23 & !b22.rotate_right(20)).rotate_right(32);
    let n22 = b22 ^ (b24 & !b23.rotate_right(28)).rotate_right(16);
    let n23 = b23 ^ (b20 & !b24).rotate_right(36);
    let n24 = b24 ^ (b21 & !b20.rotate_right(4)).rotate_right(60);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x8000_0000_0000_8009;
    let c0 = a0 ^ a5 ^ a10.rotate_right(32) ^ a15.rotate_right(28) ^ a20.rotate_right(44);
    let c1 = a1 ^ a6.rotate_right(36) ^ a11.rotate_right(56) ^ a16 ^ a21.rotate_right(32);
    let c2 = a2
        ^ a7.rotate_right(32)
        ^ a12.rotate_right(52)
        ^ a17.rotate_right(32)
        ^ a22.rotate_right(52);
    let c3 = a3 ^ a8.rotate_right(20) ^ a13 ^ a18.rotate_right(24) ^ a23;
    let c4 = a4 ^ a9.rotate_right(32) ^ a14 ^ a19.rotate_right(4) ^ a24.rotate_right(4);
    let d0 = c4 ^ c1.rotate_right(31);
    let d1 = c0 ^ c2.rotate_right(39);
    let d2 = c1 ^ c3.rotate_right(63);
    let d3 = c2 ^ c4.rotate_right(63);
    let d4 = c3 ^ c0.rotate_right(55);
    let b0 = a0 ^ d0.rotate_right(40);
    let b1 = a6 ^ d1.rotate_right(20);
    let b2 = a12 ^ d2.rotate_right(44);
    let b3 = a18 ^ d3.rotate_right(8);
    let b4 = a24 ^ d4.rotate_right(28);
    let n0 = b0 ^ (b2 & !b1.rotate_right(15)).rotate_right(49);
    let n1 = b1 ^ (b3 & !b2.rotate_right(38)).rotate_right(11);
    let n2 = b2 ^ (b4 & !b3.rotate_right(45)).rotate_right(45);
    let n3 = b3 ^ (b0 & !b4.rotate_right(30)).rotate_right(53);
    let n4 = b4 ^ (b1 & !b0).rotate_right(34);
    let b5 = a3 ^ d3.rotate_right(32);
    let b6 = a9 ^ d4;
    let b7 = a10 ^ d0.rotate_right(8);
    let b8 = a16 ^ d1.rotate_right(56);
    let b9 = a22 ^ d2.rotate_right(44);
    let n5 = b5 ^ (b7 & !b6.rotate_right(23)).rotate_right(49);
    let n6 = b6 ^ (b8 & !b7.rotate_right(2)).rotate_right(39);
    let n7 = b7 ^ (b9 & !b8.rotate_right(60)).rotate_right(2);
    let n8 = b8 ^ (b5 & !b9.rotate_right(51)).rotate_right(17);
    let n9 = b9 ^ (b6 & !b5.rotate_right(56)).rotate_right(21);
    let b10 = a1 ^ d1.rotate_right(56);
    let b11 = a7 ^ d2;
    let b12 = a13 ^ d3.rotate_right(32);
    let b13 = a19 ^ d4.rotate_right(28);
    let b14 = a20 ^ d0.rotate_right(60);
    let n10 = b10 ^ (b12 & !b11.rotate_right(19)).rotate_right(40);
    let n11 = b11 ^ (b13 & !b12.rotate_right(11)).rotate_right(34);
    let n12 = b12 ^ (b14 & !b13.rotate_right(10)).rotate_right(43);
    let n13 = b13 ^ (b10 & !b14.rotate_right(19)).rotate_right(35);
    let n14 = b14 ^ (b11 & !b10.rotate_right(5)).rotate_right(40);
    let b15 = a4 ^ d4.rotate_right(32);
    let b16 = a5 ^ d0.rotate_right(40);
    let b17 = a11 ^ d1;
    let b18 = a17 ^ d2;
    let b19 = a23 ^ d3.rotate_right(32);
    let n15 = b15 ^ (b17 & !b16.rotate_right(38)).rotate_right(41);
    let n16 = b16 ^ (b18 & !b17.rotate_right(61)).rotate_right(29);
    let n17 = b17 ^ (b19 & !b18.rotate_right(41)).rotate_right(26);
    let n18 = b18 ^ (b15 & !b19.rotate_right(3)).rotate_right(20);
    let n19 = b19 ^ (b16 & !b15.rotate_right(49)).rotate_right(12);
    let b20 = a2 ^ d2.rotate_right(32);
    let b21 = a8 ^ d3.rotate_right(12);
    let b22 = a14 ^ d4.rotate_right(32);
    let b23 = a15 ^ d0.rotate_right(12);
    let b24 = a21 ^ d1.rotate_right(24);
    let n20 = b20 ^ (b22 & !b21.rotate_right(36)).rotate_right(23);
    let n21 = b21 ^ (b23 & !b22.rotate_right(14)).rotate_right(14);
    let n22 = b22 ^ (b24 & !b23.rotate_right(13)).rotate_right(37);
    let n23 = b23 ^ (b20 & !b24.rotate_right(60)).rotate_right(55);
    let n24 = b24 ^ (b21 & !b20.rotate_right(5)).rotate_right(63);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x0000_0000_0000_008a;
    let c0 = a0
        ^ a5.rotate_right(44)
        ^ a10.rotate_right(7)
        ^ a15.rotate_right(13)
        ^ a20.rotate_right(42);
    let c1 = a1
        ^ a6.rotate_right(52)
        ^ a11.rotate_right(2)
        ^ a16.rotate_right(28)
        ^ a21.rotate_right(37);
    let c2 = a2
        ^ a7.rotate_right(44)
        ^ a12.rotate_right(62)
        ^ a17.rotate_right(5)
        ^ a22.rotate_right(16);
    let c3 = a3
        ^ a8.rotate_right(16)
        ^ a13.rotate_right(25)
        ^ a18.rotate_right(46)
        ^ a23.rotate_right(40);
    let c4 =
        a4 ^ a9.rotate_right(1) ^ a14.rotate_right(60) ^ a19.rotate_right(50) ^ a24.rotate_right(8);
    let d0 = c4 ^ c1.rotate_right(33);
    let d1 = c0 ^ c2.rotate_right(48);
    let d2 = c1 ^ c3.rotate_right(10);
    let d3 = c2 ^ c4.rotate_right(44);
    let d4 = c3 ^ c0.rotate_right(52);
    let b0 = a0 ^ d0.rotate_right(30);
    let b1 = a6 ^ d1.rotate_right(12);
    let b2 = a12 ^ d2.rotate_right(17);
    let b3 = a18 ^ d3.rotate_right(56);
    let b4 = a24 ^ d4.rotate_right(37);
    let n0 = b0 ^ (b2 & !b1.rotate_right(4)).rotate_right(4);
    let n1 = b1 ^ (b3 & !b2.rotate_right(32)).rotate_right(28);
    let n2 = b2 ^ (b4 & !b3.rotate_right(12)).rotate_right(20);
    let n3 = b3 ^ (b0 & !b4.rotate_right(24)).rotate_right(28);
    let n4 = b4 ^ (b1 & !b0.rotate_right(56)).rotate_right(48);
    let b5 = a3 ^ d3.rotate_right(38);
    let b6 = a9 ^ d4.rotate_right(44);
    let b7 = a10 ^ d0.rotate_right(23);
    let b8 = a16 ^ d1.rotate_right(36);
    let b9 = a22 ^ d2.rotate_right(63);
    let n5 = b5 ^ (b7 & !b6.rotate_right(7)).rotate_right(21);
    let n6 = b6 ^ (b8 & !b7.rotate_right(21)).rotate_right(36);
    let n7 = b7 ^ (b9 & !b8.rotate_right(43));
    let n8 = b8 ^ (b5 & !b9.rotate_right(21));
    let n9 = b9 ^ (b6 & !b5.rotate_right(36)).rotate_right(7);
    let b10 = a1 ^ d1;
    let b11 = a7 ^ d2.rotate_right(35);
    let b12 = a13 ^ d3.rotate_right(13);
    let b13 = a19 ^ d4.rotate_right(59);
    let b14 = a20 ^ d0.rotate_right(52);
    let n10 = b10 ^ (b12 & !b11.rotate_right(12)).rotate_right(12);
    let n11 = b11 ^ (b13 & !b12.rotate_right(3)).rotate_right(49);
    let n12 = b12 ^ (b14 & !b13.rotate_right(48)).rotate_right(13);
    let n13 = b13 ^ (b10 & !b14.rotate_right(25)).rotate_right(55);
    let n14 = b14 ^ (b11 & !b10.rotate_right(40)).rotate_right(63);
    let b15 = a4 ^ d4.rotate_right(45);
    let b16 = a5 ^ d0.rotate_right(50);
    let b17 = a11 ^ d1.rotate_right(62);
    let b18 = a17 ^ d2.rotate_right(10);
    let b19 = a23 ^ d3.rotate_right(62);
    let n15 = b15 ^ (b17 & !b16.rotate_right(16)).rotate_right(53);
    let n16 = b16 ^ (b18 & !b17.rotate_right(17)).rotate_right(31);
    let n17 = b17 ^ (b19 & !b18.rotate_right(44)).rotate_right(3);
    let n18 = b18 ^ (b15 & !b19.rotate_right(56)).rotate_right(28);
    let n19 = b19 ^ (b16 & !b15.rotate_right(59)).rotate_right(13);
    let b20 = a2 ^ d2.rotate_right(15);
    let b21 = a8 ^ d3.rotate_right(22);
    let b22 = a14 ^ d4.rotate_right(49);
    let b23 = a15 ^ d0.rotate_right(17);
    let b24 = a21 ^ d1.rotate_right(27);
    let n20 = b20 ^ (b22 & !b21.rotate_right(49));
    let n21 = b21 ^ (b23 & !b22.rotate_right(15));
    let n22 = b22 ^ (b24 & !b23.rotate_right(1)).rotate_right(48);
    let n23 = b23 ^ (b20 & !b24.rotate_right(48)).rotate_right(15);
    let n24 = b24 ^ (b21 & !b20.rotate_right(15)).rotate_right(1);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x0000_0000_0000_0088;
    let c0 = a0
        ^ a5.rotate_right(47)
        ^ a10.rotate_right(63)
        ^ a15.rotate_right(3)
        ^ a20.rotate_right(51);
    let c1 = a1 ^ a6.rotate_right(3) ^ a11.rotate_right(15) ^ a16 ^ a21.rotate_right(28);
    let c2 = a2 ^ a7 ^ a12.rotate_right(7) ^ a17.rotate_right(52) ^ a22.rotate_right(47);
    let c3 = a3 ^ a8.rotate_right(11) ^ a13.rotate_right(36) ^ a18.rotate_right(3) ^ a23;
    let c4 = a4 ^ a9.rotate_right(44) ^ a14 ^ a19.rotate_right(35) ^ a24.rotate_right(11);
    let d0 = c4 ^ c1.rotate_right(47);
    let d1 = c0 ^ c2.rotate_right(3);
    let d2 = c1 ^ c3.rotate_right(27);
    let d3 = c2 ^ c4.rotate_right(19);
    let d4 = c3 ^ c0.rotate_right(27);
    let b0 = a0 ^ d0.rotate_right(24);
    let b1 = a6 ^ d1.rotate_right(53);
    let b2 = a12 ^ d2.rotate_right(61);
    let b3 = a18 ^ d3.rotate_right(29);
    let b4 = a24 ^ d4.rotate_right(1);
    let n0 = b0 ^ (b2 & !b1.rotate_right(63)).rotate_right(32);
    let n1 = b1 ^ (b3 & !b2.rotate_right(14)).rotate_right(51);
    let n2 = b2 ^ (b4 & !b3.rotate_right(61)).rotate_right(53);
    let n3 = b3 ^ (b0 & !b4.rotate_right(21)).rotate_right(46);
    let n4 = b4 ^ (b1 & !b0.rotate_right(33)).rotate_right(10);
    let b5 = a3 ^ d3.rotate_right(32);
    let b6 = a9 ^ d4.rotate_right(32);
    let b7 = a10 ^ d0.rotate_right(25);
    let b8 = a16 ^ d1.rotate_right(56);
    let b9 = a22 ^ d2.rotate_right(21);
    let n5 = b5 ^ (b7 & !b6.rotate_right(52)).rotate_right(52);
    let n6 = b6 ^ (b8 & !b7.rotate_right(33)).rotate_right(43);
    let n7 = b7 ^ (b9 & !b8.rotate_right(37)).rotate_right(58);
    let n8 = b8 ^ (b5 & !b9.rotate_right(46)).rotate_right(45);
    let n9 = b9 ^ (b6 & !b5.rotate_right(24)).rotate_right(58);
    let b10 = a1 ^ d1.rotate_right(56);
    let b11 = a7 ^ d2.rotate_right(4);
    let b12 = a13 ^ d3.rotate_right(60);
    let b13 = a19 ^ d4.rotate_right(41);
    let b14 = a20 ^ d0.rotate_right(37);
    let n10 = b10 ^ (b12 & !b11.rotate_right(15)).rotate_right(40);
    let n11 = b11 ^ (b13 & !b12.rotate_right(60)).rotate_right(53);
    let n12 = b12 ^ (b14 & !b13.rotate_right(18)).rotate_right(50);
    let n13 = b13 ^ (b10 & !b14.rotate_right(26)).rotate_right(20);
    let n14 = b14 ^ (b11 & !b10.rotate_right(9)).rotate_right(29);
    let b15 = a4 ^ d4.rotate_right(12);
    let b16 = a5 ^ d0.rotate_right(41);
    let b17 = a11 ^ d1.rotate_right(41);
    let b18 = a17 ^ d2.rotate_right(16);
    let b19 = a23 ^ d3.rotate_right(32);
    let n15 = b15 ^ (b17 & !b16.rotate_right(62)).rotate_right(16);
    let n16 = b16 ^ (b18 & !b17.rotate_right(36)).rotate_right(30);
    let n17 = b17 ^ (b19 & !b18.rotate_right(61)).rotate_right(31);
    let n18 = b18 ^ (b15 & !b19.rotate_right(47)).rotate_right(20);
    let n19 = b19 ^ (b16 & !b15.rotate_right(50)).rotate_right(31);
    let b20 = a2 ^ d2.rotate_right(4);
    let b21 = a8 ^ d3.rotate_right(21);
    let b22 = a14 ^ d4.rotate_right(12);
    let b23 = a15 ^ d0.rotate_right(21);
    let b24 = a21 ^ d1.rotate_right(28);
    let n20 = b20 ^ (b22 & !b21.rotate_right(7)).rotate_right(43);
    let n21 = b21 ^ (b23 & !b22.rotate_right(23)).rotate_right(34);
    let n22 = b22 ^ (b24 & !b23.rotate_right(56)).rotate_right(49);
    let n23 = b23 ^ (b20 & !b24.rotate_right(28)).rotate_right(44);
    let n24 = b24 ^ (b21 & !b20.rotate_right(14)).rotate_right(22);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x0000_0000_8000_8009;
    let c0 =
        a0 ^ a5.rotate_right(8) ^ a10.rotate_right(7) ^ a15.rotate_right(61) ^ a20.rotate_right(6);
    let c1 = a1
        ^ a6.rotate_right(17)
        ^ a11.rotate_right(31)
        ^ a16.rotate_right(44)
        ^ a21.rotate_right(25);
    let c2 = a2
        ^ a7.rotate_right(28)
        ^ a12.rotate_right(15)
        ^ a17.rotate_right(45)
        ^ a22.rotate_right(17);
    let c3 =
        a3 ^ a8.rotate_right(9) ^ a13.rotate_right(33) ^ a18.rotate_right(23) ^ a23.rotate_right(8);
    let c4 = a4
        ^ a9.rotate_right(33)
        ^ a14.rotate_right(12)
        ^ a19.rotate_right(23)
        ^ a24.rotate_right(13);
    let d0 = c4 ^ c1.rotate_right(9);
    let d1 = c0 ^ c2.rotate_right(31);
    let d2 = c1 ^ c3.rotate_right(50);
    let d3 = c2 ^ c4.rotate_right(52);
    let d4 = c3 ^ c0.rotate_right(45);
    let b0 = a0 ^ d0.rotate_right(21);
    let b1 = a6 ^ d1.rotate_right(16);
    let b2 = a12 ^ d2.rotate_right(48);
    let b3 = a18 ^ d3.rotate_right(55);
    let b4 = a24 ^ d4.rotate_right(48);
    let n0 = b0 ^ (b2 & !b1).rotate_right(4);
    let n1 = b1 ^ (b3 & !b2.rotate_right(48)).rotate_right(16);
    let n2 = b2 ^ (b4 & !b3).rotate_right(16);
    let n3 = b3 ^ (b0 & !b4.rotate_right(20)).rotate_right(44);
    let n4 = b4 ^ (b1 & !b0.rotate_right(60)).rotate_right(48);
    let b5 = a3 ^ d3.rotate_right(14);
    let b6 = a9 ^ d4.rotate_right(28);
    let b7 = a10 ^ d0.rotate_right(14);
    let b8 = a16 ^ d1.rotate_right(53);
    let b9 = a22 ^ d2.rotate_right(46);
    let n5 = b5 ^ (b7 & !b6.rotate_right(30)).rotate_right(14);
    let n6 = b6 ^ (b8 & !b7.rotate_right(38)).rotate_right(60);
    let n7 = b7 ^ (b9 & !b8.rotate_right(42)).rotate_right(48);
    let n8 = b8 ^ (b5 & !b9.rotate_right(62)).rotate_right(24);
    let n9 = b9 ^ (b6 & !b5.rotate_right(20)).rotate_right(46);
    let b10 = a1 ^ d1.rotate_right(33);
    let b11 = a7 ^ d2.rotate_right(35);
    let b12 = a13 ^ d3.rotate_right(45);
    let b13 = a19 ^ d4.rotate_right(38);
    let b14 = a20 ^ d0.rotate_right(15);
    let n10 = b10 ^ (b12 & !b11.rotate_right(28)).rotate_right(60);
    let n11 = b11 ^ (b13 & !b12.rotate_right(54)).rotate_right(46);
    let n12 = b12 ^ (b14 & !b13.rotate_right(48)).rotate_right(26);
    let n13 = b13 ^ (b10 & !b14.rotate_right(22)).rotate_right(58);
    let n14 = b14 ^ (b11 & !b10.rotate_right(40)).rotate_right(2);
    let b15 = a4 ^ d4.rotate_right(61);
    let b16 = a5 ^ d0.rotate_right(13);
    let b17 = a11 ^ d1.rotate_right(2);
    let b18 = a17 ^ d2.rotate_right(18);
    let b19 = a23 ^ d3.rotate_right(6);
    let n15 = b15 ^ (b17 & !b16.rotate_right(48)).rotate_right(58);
    let n16 = b16 ^ (b18 & !b17.rotate_right(54)).rotate_right(26);
    let n17 = b17 ^ (b19 & !b18.rotate_right(28)).rotate_right(46);
    let n18 = b18 ^ (b15 & !b19.rotate_right(40)).rotate_right(60);
    let n19 = b19 ^ (b16 & !b15.rotate_right(22)).rotate_right(2);
    let b20 = a2 ^ d2.rotate_right(63);
    let b21 = a8 ^ d3.rotate_right(5);
    let b22 = a14 ^ d4.rotate_right(49);
    let b23 = a15 ^ d0.rotate_right(24);
    let b24 = a21 ^ d1.rotate_right(8);
    let n20 = b20 ^ (b22 & !b21.rotate_right(42)).rotate_right(24);
    let n21 = b21 ^ (b23 & !b22.rotate_right(38)).rotate_right(48);
    let n22 = b22 ^ (b24 & !b23.rotate_right(30)).rotate_right(60);
    let n23 = b23 ^ (b20 & !b24.rotate_right(20)).rotate_right(14);
    let n24 = b24 ^ (b21 & !b20.rotate_right(62)).rotate_right(46);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x0000_0000_8000_000a;
    let c0 = a0
        ^ a5.rotate_right(54)
        ^ a10.rotate_right(30)
        ^ a15.rotate_right(58)
        ^ a20.rotate_right(34);
    let c1 = a1
        ^ a6.rotate_right(30)
        ^ a11.rotate_right(50)
        ^ a16.rotate_right(32)
        ^ a21.rotate_right(32);
    let c2 = a2 ^ a7 ^ a12.rotate_right(22) ^ a17.rotate_right(48) ^ a22.rotate_right(54);
    let c3 = a3 ^ a8.rotate_right(10) ^ a13.rotate_right(16) ^ a18.rotate_right(42) ^ a23;
    let c4 = a4
        ^ a9.rotate_right(32)
        ^ a14.rotate_right(32)
        ^ a19.rotate_right(14)
        ^ a24.rotate_right(34);
    let d0 = c4 ^ c1.rotate_right(47);
    let d1 = c0 ^ c2.rotate_right(3);
    let d2 = c1 ^ c3.rotate_right(15);
    let d3 = c2 ^ c4.rotate_right(15);
    let d4 = c3 ^ c0.rotate_right(43);
    let b0 = a0 ^ d0.rotate_right(20);
    let b1 = a6 ^ d1.rotate_right(30);
    let b2 = a12 ^ d2.rotate_right(42);
    let b3 = a18 ^ d3.rotate_right(6);
    let b4 = a24 ^ d4.rotate_right(30);
    let n0 = b0 ^ (b2 & !b1.rotate_right(7)).rotate_right(47);
    let n1 = b1 ^ (b3 & !b2.rotate_right(6)).rotate_right(51);
    let n2 = b2 ^ (b4 & !b3.rotate_right(1)).rotate_right(57);
    let n3 = b3 ^ (b0 & !b4.rotate_right(40)).rotate_right(23);
    let n4 = b4 ^ (b1 & !b0.rotate_right(10)).rotate_right(14);
    let b5 = a3 ^ d3.rotate_right(48);
    let b6 = a9 ^ d4.rotate_right(32);
    let b7 = a10 ^ d0.rotate_right(54);
    let b8 = a16 ^ d1.rotate_right(28);
    let b9 = a22 ^ d2.rotate_right(10);
    let n5 = b5 ^ (b7 & !b6.rotate_right(5)).rotate_right(35);
    let n6 = b6 ^ (b8 & !b7.rotate_right(36)).rotate_right(23);
    let n7 = b7 ^ (b9 & !b8.rotate_right(58)).rotate_right(34);
    let n8 = b8 ^ (b5 & !b9.rotate_right(5)).rotate_right(1);
    let n9 = b9 ^ (b6 & !b5.rotate_right(24)).rotate_right(35);
    let b10 = a1 ^ d1.rotate_right(60);
    let b11 = a7 ^ d2;
    let b12 = a13 ^ d3.rotate_right(32);
    let b13 = a19 ^ d4.rotate_right(50);
    let b14 = a20 ^ d0.rotate_right(50);
    let n10 = b10 ^ (b12 & !b11.rotate_right(51)).rotate_right(8);
    let n11 = b11 ^ (b13 & !b12.rotate_right(49)).rotate_right(28);
    let n12 = b12 ^ (b14 & !b13.rotate_right(10)).rotate_right(5);
    let n13 = b13 ^ (b10 & !b14.rotate_right(13)).rotate_right(41);
    let n14 = b14 ^ (b11 & !b10.rotate_right(5)).rotate_right(46);
    let b15 = a4 ^ d4;
    let b16 = a5 ^ d0.rotate_right(30);
    let b17 = a11 ^ d1.rotate_right(10);
    let b18 = a17 ^ d2.rotate_right(16);
    let b19 = a23 ^ d3.rotate_right(48);
    let n15 = b15 ^ (b17 & !b16.rotate_right(38)).rotate_right(51);
    let n16 = b16 ^ (b18 & !b17.rotate_right(7)).rotate_right(19);
    let n17 = b17 ^ (b19 & !b18.rotate_right(9)).rotate_right(48);
    let n18 = b18 ^ (b15 & !b19.rotate_right(35)).rotate_right(20);
    let n19 = b19 ^ (b16 & !b15.rotate_right(39)).rotate_right(54);
    let b20 = a2 ^ d2;
    let b21 = a8 ^ d3.rotate_right(38);
    let b22 = a14 ^ d4.rotate_right(32);
    let b23 = a15 ^ d0.rotate_right(26);
    let b24 = a21 ^ d1.rotate_right(28);
    let n20 = b20 ^ (b22 & !b21.rotate_right(26)).rotate_right(7);
    let n21 = b21 ^ (b23 & !b22.rotate_right(60)).rotate_right(42);
    let n22 = b22 ^ (b24 & !b23.rotate_right(47)).rotate_right(21);
    let n23 = b23 ^ (b20 & !b24.rotate_right(28)).rotate_right(53);
    let n24 = b24 ^ (b21 & !b20.rotate_right(31)).rotate_right(5);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x0000_0000_8000_808b;
    let c0 =
        a0 ^ a5.rotate_right(56) ^ a10.rotate_right(3) ^ a15.rotate_right(57) ^ a20.rotate_right(6);
    let c1 = a1
        ^ a6.rotate_right(42)
        ^ a11.rotate_right(8)
        ^ a16.rotate_right(28)
        ^ a21.rotate_right(49);
    let c2 = a2
        ^ a7.rotate_right(44)
        ^ a12.rotate_right(28)
        ^ a17.rotate_right(61)
        ^ a22.rotate_right(30);
    let c3 = a3
        ^ a8.rotate_right(14)
        ^ a13.rotate_right(49)
        ^ a18.rotate_right(60)
        ^ a23.rotate_right(40);
    let c4 = a4
        ^ a9.rotate_right(21)
        ^ a14.rotate_right(40)
        ^ a19.rotate_right(52)
        ^ a24.rotate_right(58);
    let d0 = c4 ^ c1.rotate_right(13);
    let d1 = c0 ^ c2.rotate_right(46);
    let d2 = c1 ^ c3.rotate_right(50);
    let d3 = c2 ^ c4.rotate_right(56);
    let d4 = c3 ^ c0.rotate_right(22);
    let b0 = a0 ^ d0.rotate_right(40);
    let b1 = a6 ^ d1.rotate_right(32);
    let b2 = a12 ^ d2.rotate_right(43);
    let b3 = a18 ^ d3.rotate_right(10);
    let b4 = a24 ^ d4.rotate_right(7);
    let n0 = b0 ^ (b2 & !b1.rotate_right(20)).rotate_right(32);
    let n1 = b1 ^ (b3 & !b2.rotate_right(16)).rotate_right(28);
    let n2 = b2 ^ (b4 & !b3.rotate_right(60)).rotate_right(52);
    let n3 = b3 ^ (b0 & !b4.rotate_right(20)).rotate_right(48);
    let n4 = b4 ^ (b1 & !b0.rotate_right(12)).rotate_right(32);
    let b5 = a3 ^ d3.rotate_right(6);
    let b6 = a9 ^ d4.rotate_right(44);
    let b7 = a10 ^ d0.rotate_right(37);
    let b8 = a16 ^ d1.rotate_right(46);
    let b9 = a22 ^ d2.rotate_right(41);
    let n5 = b5 ^ (b7 & !b6.rotate_right(41)).rotate_right(51);
    let n6 = b6 ^ (b8 & !b7.rotate_right(27)).rotate_right(60);
    let n7 = b7 ^ (b9 & !b8.rotate_right(21)).rotate_right(16);
    let n8 = b8 ^ (b5 & !b9.rotate_right(3)).rotate_right(40);
    let n9 = b9 ^ (b6 & !b5.rotate_right(36)).rotate_right(25);
    let b10 = a1 ^ d1.rotate_right(10);
    let b11 = a7 ^ d2.rotate_right(27);
    let b12 = a13 ^ d3.rotate_right(21);
    let b13 = a19 ^ d4.rotate_right(13);
    let b14 = a20 ^ d0.rotate_right(34);
    let n10 = b10 ^ (b12 & !b11.rotate_right(20)).rotate_right(12);
    let n11 = b11 ^ (b13 & !b12.rotate_right(45)).rotate_right(63);
    let n12 = b12 ^ (b14 & !b13.rotate_right(32)).rotate_right(51);
    let n13 = b13 ^ (b10 & !b14.rotate_right(63)).rotate_right(33);
    let n14 = b14 ^ (b11 & !b10.rotate_right(32)).rotate_right(33);
    let b15 = a4 ^ d4.rotate_right(1);
    let b16 = a5 ^ d0.rotate_right(48);
    let b17 = a11 ^ d1.rotate_right(2);
    let b18 = a17 ^ d2.rotate_right(10);
    let b19 = a23 ^ d3.rotate_right(30);
    let n15 = b15 ^ (b17 & !b16.rotate_right(32)).rotate_right(39);
    let n16 = b16 ^ (b18 & !b17.rotate_right(23)).rotate_right(9);
    let n17 = b17 ^ (b19 & !b18.rotate_right(4)).rotate_right(37);
    let n18 = b18 ^ (b15 & !b19.rotate_right(12)).rotate_right(48);
    let n19 = b19 ^ (b16 & !b15.rotate_right(57)).rotate_right(59);
    let b20 = a2 ^ d2.rotate_right(7);
    let b21 = a8 ^ d3.rotate_right(56);
    let b22 = a14 ^ d4.rotate_right(25);
    let b23 = a15 ^ d0.rotate_right(47);
    let b24 = a21 ^ d1.rotate_right(25);
    let n20 = b20 ^ (b22 & !b21.rotate_right(23)).rotate_right(56);
    let n21 = b21 ^ (b23 & !b22.rotate_right(25)).rotate_right(16);
    let n22 = b22 ^ (b24 & !b23.rotate_right(43)).rotate_right(60);
    let n23 = b23 ^ (b20 & !b24.rotate_right(52)).rotate_right(33);
    let n24 = b24 ^ (b21 & !b20.rotate_right(49)).rotate_right(27);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x8000_0000_0000_008b;
    let c0 = a0
        ^ a5.rotate_right(13)
        ^ a10.rotate_right(53)
        ^ a15.rotate_right(13)
        ^ a20.rotate_right(49);
    let c1 = a1
        ^ a6.rotate_right(53)
        ^ a11.rotate_right(33)
        ^ a16.rotate_right(32)
        ^ a21.rotate_right(12);
    let c2 = a2
        ^ a7.rotate_right(32)
        ^ a12.rotate_right(33)
        ^ a17.rotate_right(20)
        ^ a22.rotate_right(9);
    let c3 = a3 ^ a8.rotate_right(21) ^ a13.rotate_right(4) ^ a18.rotate_right(13) ^ a23;
    let c4 = a4
        ^ a9.rotate_right(60)
        ^ a14.rotate_right(32)
        ^ a19.rotate_right(5)
        ^ a24.rotate_right(17);
    let d0 = c4 ^ c1.rotate_right(31);
    let d1 = c0 ^ c2.rotate_right(31);
    let d2 = c1 ^ c3.rotate_right(27);
    let d3 = c2 ^ c4.rotate_right(51);
    let d4 = c3 ^ c0.rotate_right(47);
    let b0 = a0 ^ d0.rotate_right(20);
    let b1 = a6 ^ d1.rotate_right(23);
    let b2 = a12 ^ d2.rotate_right(51);
    let b3 = a18 ^ d3.rotate_right(3);
    let b4 = a24 ^ d4.rotate_right(43);
    let n0 = b0 ^ (b2 & !b1.rotate_right(39)).rotate_right(22);
    let n1 = b1 ^ (b3 & !b2.rotate_right(14)).rotate_right(11);
    let n2 = b2 ^ (b4 & !b3.rotate_right(49)).rotate_right(1);
    let n3 = b3 ^ (b0 & !b4.rotate_right(23)).rotate_right(56);
    let n4 = b4 ^ (b1 & !b0.rotate_right(3)).rotate_right(38);
    let b5 = a3 ^ d3.rotate_right(16);
    let b6 = a9 ^ d4;
    let b7 = a10 ^ d0.rotate_right(31);
    let b8 = a16 ^ d1.rotate_right(44);
    let b9 = a22 ^ d2.rotate_right(11);
    let n5 = b5 ^ (b7 & !b6.rotate_right(10)).rotate_right(62);
    let n6 = b6 ^ (b8 & !b7.rotate_right(11)).rotate_right(43);
    let n7 = b7 ^ (b9 & !b8.rotate_right(59)).rotate_right(58);
    let n8 = b8 ^ (b5 & !b9.rotate_right(56)).rotate_right(13);
    let n9 = b9 ^ (b6 & !b5.rotate_right(56)).rotate_right(16);
    let b10 = a1 ^ d1.rotate_right(12);
    let b11 = a7 ^ d2.rotate_right(52);
    let b12 = a13 ^ d3.rotate_right(12);
    let b13 = a19 ^ d4.rotate_right(55);
    let b14 = a20 ^ d0.rotate_right(35);
    let n10 = b10 ^ (b12 & !b11.rotate_right(63)).rotate_right(8);
    let n11 = b11 ^ (b13 & !b12.rotate_right(42)).rotate_right(23);
    let n12 = b12 ^ (b14 & !b13.rotate_right(50)).rotate_right(36);
    let n13 = b13 ^ (b10 & !b14.rotate_right(44)).rotate_right(34);
    let n14 = b14 ^ (b11 & !b10.rotate_right(57)).rotate_right(27);
    let b15 = a4 ^ d4.rotate_right(60);
    let b16 = a5 ^ d0.rotate_right(7);
    let b17 = a11 ^ d1.rotate_right(43);
    let b18 = a17 ^ d2;
    let b19 = a23 ^ d3.rotate_right(16);
    let n15 = b15 ^ (b17 & !b16.rotate_right(30)).rotate_right(18);
    let n16 = b16 ^ (b18 & !b17.rotate_right(38)).rotate_right(60);
    let n17 = b17 ^ (b19 & !b18.rotate_right(13)).rotate_right(13);
    let n18 = b18 ^ (b15 & !b19.rotate_right(31)).rotate_right(20);
    let n19 = b19 ^ (b16 & !b15.rotate_right(16)).rotate_right(17);
    let b20 = a2 ^ d2.rotate_right(20);
    let b21 = a8 ^ d3.rotate_right(59);
    let b22 = a14 ^ d4.rotate_right(28);
    let b23 = a15 ^ d0.rotate_right(7);
    let b24 = a21 ^ d1;
    let n20 = b20 ^ (b22 & !b21.rotate_right(33)).rotate_right(43);
    let n21 = b21 ^ (b23 & !b22.rotate_right(41)).rotate_right(54);
    let n22 = b22 ^ (b24 & !b23.rotate_right(38)).rotate_right(49);
    let n23 = b23 ^ (b20 & !b24.rotate_right(28)).rotate_right(62);
    let n24 = b24 ^ (b21 & !b20.rotate_right(52)).rotate_right(48);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x8000_0000_0000_8089;
    let c0 = a0
        ^ a5.rotate_right(52)
        ^ a10.rotate_right(51)
        ^ a15.rotate_right(57)
        ^ a20.rotate_right(34);
    let c1 = a1
        ^ a6.rotate_right(63)
        ^ a11.rotate_right(61)
        ^ a16.rotate_right(44)
        ^ a21.rotate_right(49);
    let c2 = a2
        ^ a7.rotate_right(28)
        ^ a12.rotate_right(37)
        ^ a17.rotate_right(53)
        ^ a22.rotate_right(55);
    let c3 = a3
        ^ a8.rotate_right(31)
        ^ a13.rotate_right(9)
        ^ a18.rotate_right(29)
        ^ a23.rotate_right(28);
    let c4 =
        a4 ^ a9.rotate_right(21) ^ a14.rotate_right(8) ^ a19.rotate_right(1) ^ a24.rotate_right(39);
    let d0 = c4 ^ c1.rotate_right(37);
    let d1 = c0 ^ c2.rotate_right(21);
    let d2 = c1 ^ c3.rotate_right(10);
    let d3 = c2 ^ c4;
    let d4 = c3 ^ c0.rotate_right(55);
    let b0 = a0 ^ d0.rotate_right(23);
    let b1 = a6 ^ d1.rotate_right(4);
    let b2 = a12 ^ d2.rotate_right(2);
    let b3 = a18 ^ d3.rotate_right(49);
    let b4 = a24 ^ d4.rotate_right(10);
    let n0 = b0 ^ (b2 & !b1).rotate_right(16);
    let n1 = b1 ^ (b3 & !b2);
    let n2 = b2 ^ (b4 & !b3.rotate_right(32)).rotate_right(32);
    let n3 = b3 ^ (b0 & !b4.rotate_right(48)).rotate_right(48);
    let n4 = b4 ^ (b1 & !b0.rotate_right(48)).rotate_right(32);
    let b5 = a3 ^ d3.rotate_right(14);
    let b6 = a9 ^ d4.rotate_right(28);
    let b7 = a10 ^ d0.rotate_right(36);
    let b8 = a16 ^ d1.rotate_right(23);
    let b9 = a22 ^ d2.rotate_right(48);
    let n5 = b5 ^ (b7 & !b6.rotate_right(40)).rotate_right(4);
    let n6 = b6 ^ (b8 & !b7.rotate_right(52)).rotate_right(36);
    let n7 = b7 ^ (b9 & !b8.rotate_right(44)).rotate_right(32);
    let n8 = b8 ^ (b5 & !b9.rotate_right(36)).rotate_right(48);
    let n9 = b9 ^ (b6 & !b5.rotate_right(20)).rotate_right(8);
    let b10 = a1 ^ d1.rotate_right(3);
    let b11 = a7 ^ d2.rotate_right(11);
    let b12 = a13 ^ d3.rotate_right(5);
    let b13 = a19 ^ d4.rotate_right(48);
    let b14 = a20 ^ d0.rotate_right(53);
    let n10 = b10 ^ (b12 & !b11.rotate_right(52)).rotate_right(60);
    let n11 = b11 ^ (b13 & !b12.rotate_right(40)).rotate_right(36);
    let n12 = b12 ^ (b14 & !b13).rotate_right(24);
    let n13 = b13 ^ (b10 & !b14.rotate_right(20)).rotate_right(44);
    let n14 = b14 ^ (b11 & !b10.rotate_right(16)).rotate_right(28);
    let b15 = a4 ^ d4.rotate_right(49);
    let b16 = a5 ^ d0.rotate_right(35);
    let b17 = a11 ^ d1.rotate_right(6);
    let b18 = a17 ^ d2.rotate_right(50);
    let b19 = a23 ^ d3.rotate_right(50);
    let n15 = b15 ^ (b17 & !b16.rotate_right(32)).rotate_right(52);
    let n16 = b16 ^ (b18 & !b17.rotate_right(52)).rotate_right(44);
    let n17 = b17 ^ (b19 & !b18.rotate_right(16)).rotate_right(60);
    let n18 = b18 ^ (b15 & !b19.rotate_right(48));
    let n19 = b19 ^ (b16 & !b15.rotate_right(44)).rotate_right(36);
    let b20 = a2 ^ d2.rotate_right(39);
    let b21 = a8 ^ d3.rotate_right(47);
    let b22 = a14 ^ d4.rotate_right(41);
    let b23 = a15 ^ d0.rotate_right(30);
    let b24 = a21 ^ d1.rotate_right(18);
    let n20 = b20 ^ (b22 & !b21.rotate_right(56)).rotate_right(32);
    let n21 = b21 ^ (b23 & !b22.rotate_right(40)).rotate_right(32);
    let n22 = b22 ^ (b24 & !b23.rotate_right(36)).rotate_right(52);
    let n23 = b23 ^ (b20 & !b24.rotate_right(20)).rotate_right(8);
    let n24 = b24 ^ (b21 & !b20.rotate_right(40)).rotate_right(4);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x8000_0000_0000_8003;
    let c0 = a0
        ^ a5.rotate_right(44)
        ^ a10.rotate_right(60)
        ^ a15.rotate_right(60)
        ^ a20.rotate_right(24);
    let c1 = a1 ^ a6.rotate_right(8) ^ a11.rotate_right(28) ^ a16 ^ a21.rotate_right(32);
    let c2 = a2
        ^ a7.rotate_right(32)
        ^ a12.rotate_right(40)
        ^ a17.rotate_right(32)
        ^ a22.rotate_right(40);
    let c3 = a3 ^ a8.rotate_right(44) ^ a13 ^ a18.rotate_right(44) ^ a23;
    let c4 = a4
        ^ a9.rotate_right(32)
        ^ a14.rotate_right(32)
        ^ a19.rotate_right(60)
        ^ a24.rotate_right(60);
    let d0 = c4 ^ c1.rotate_right(31);
    let d1 = c0 ^ c2.rotate_right(15);
    let d2 = c1 ^ c3.rotate_right(63);
    let d3 = c2 ^ c4.rotate_right(31);
    let d4 = c3 ^ c0.rotate_right(47);
    let b0 = a0 ^ d0.rotate_right(48);
    let b1 = a6 ^ d1.rotate_right(40);
    let b2 = a12 ^ d2.rotate_right(24);
    let b3 = a18 ^ d3.rotate_right(20);
    let b4 = a24 ^ d4.rotate_right(36);
    let n0 = b0 ^ (b2 & !b1.rotate_right(31)).rotate_right(13);
    let n1 = b1 ^ (b3 & !b2.rotate_right(38)).rotate_right(59);
    let n2 = b2 ^ (b4 & !b3.rotate_right(9)).rotate_right(17);
    let n3 = b3 ^ (b0 & !b4.rotate_right(30)).rotate_right(25);
    let n4 = b4 ^ (b1 & !b0.rotate_right(20)).rotate_right(14);
    let b5 = a3 ^ d3;
    let b6 = a9 ^ d4;
    let b7 = a10 ^ d0.rotate_right(52);
    let b8 = a16 ^ d1.rotate_right(48);
    let b9 = a22 ^ d2.rotate_right(24);
    let n5 = b5 ^ (b7 & !b6.rotate_right(3)).rotate_right(5);
    let n6 = b6 ^ (b8 & !b7.rotate_right(22)).rotate_right(39);
    let n7 = b7 ^ (b9 & !b8.rotate_right(40)).rotate_right(2);
    let n8 = b8 ^ (b5 & !b9.rotate_right(7)).rotate_right(17);
    let n9 = b9 ^ (b6 & !b5.rotate_right(56)).rotate_right(1);
    let b10 = a1 ^ d1.rotate_right(48);
    let b11 = a7 ^ d2.rotate_right(32);
    let b12 = a13 ^ d3;
    let b13 = a19 ^ d4.rotate_right(36);
    let b14 = a20 ^ d0.rotate_right(24);
    let n10 = b10 ^ (b12 & !b11.rotate_right(51)).rotate_right(40);
    let n11 = b11 ^ (b13 & !b12.rotate_right(19)).rotate_right(58);
    let n12 = b12 ^ (b14 & !b13.rotate_right(30)).rotate_right(15);
    let n13 = b13 ^ (b10 & !b14.rotate_right(55)).rotate_right(43);
    let n14 = b14 ^ (b11 & !b10.rotate_right(37)).rotate_right(36);
    let b15 = a4 ^ d4.rotate_right(32);
    let b16 = a5 ^ d0.rotate_right(4);
    let b17 = a11 ^ d1.rotate_right(20);
    let b18 = a17 ^ d2.rotate_right(32);
    let b19 = a23 ^ d3;
    let n15 = b15 ^ (b17 & !b16.rotate_right(38)).rotate_right(13);
    let n16 = b16 ^ (b18 & !b17.rotate_right(1)).rotate_right(25);
    let n17 = b17 ^ (b19 & !b18.rotate_right(9)).rotate_right(54);
    let n18 = b18 ^ (b15 & !b19.rotate_right(3)).rotate_right(52);
    let n19 = b19 ^ (b16 & !b15.rotate_right(13)).rotate_right(48);
    let b20 = a2 ^ d2;
    let b21 = a8 ^ d3.rotate_right(20);
    let b22 = a14 ^ d4;
    let b23 = a15 ^ d0.rotate_right(52);
    let b24 = a21 ^ d1.rotate_right(16);
    let n20 = b20 ^ (b22 & !b21.rotate_right(28)).rotate_right(23);
    let n21 = b21 ^ (b23 & !b22.rotate_right(22)).rotate_right(14);
    let n22 = b22 ^ (b24 & !b23.rotate_right(37)).rotate_right(5);
    let n23 = b23 ^ (b20 & !b24.rotate_right(28)).rotate_right(63);
    let n24 = b24 ^ (b21 & !b20.rotate_right(13)).rotate_right(23);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x8000_0000_0000_8002;
    let c0 = a0
        ^ a5.rotate_right(52)
        ^ a10.rotate_right(15)
        ^ a15.rotate_right(21)
        ^ a20.rotate_right(18);
    let c1 = a1
        ^ a6.rotate_right(16)
        ^ a11.rotate_right(62)
        ^ a16.rotate_right(28)
        ^ a21.rotate_right(25);
    let c2 = a2
        ^ a7.rotate_right(44)
        ^ a12.rotate_right(42)
        ^ a17.rotate_right(21)
        ^ a22.rotate_right(28);
    let c3 = a3
        ^ a8.rotate_right(60)
        ^ a13.rotate_right(61)
        ^ a18.rotate_right(58)
        ^ a23.rotate_right(44);
    let c4 = a4
        ^ a9.rotate_right(29)
        ^ a14.rotate_right(40)
        ^ a19.rotate_right(58)
        ^ a24.rotate_right(16);
    let d0 = c4 ^ c1.rotate_right(13);
    let d1 = c0 ^ c2.rotate_right(12);
    let d2 = c1 ^ c3.rotate_right(58);
    let d3 = c2 ^ c4.rotate_right(16);
    let d4 = c3 ^ c0.rotate_right(24);
    let b0 = a0 ^ d0.rotate_right(30);
    let b1 = a6 ^ d1.rotate_right(4);
    let b2 = a12 ^ d2.rotate_right(53);
    let b3 = a18 ^ d3.rotate_right(44);
    let b4 = a24 ^ d4.rotate_right(57);
    let n0 = b0 ^ (b2 & !b1.rotate_right(4)).rotate_right(12);
    let n1 = b1 ^ (b3 & !b2).rotate_right(60);
    let n2 = b2 ^ (b4 & !b3.rotate_right(44)).rotate_right(20);
    let n3 = b3 ^ (b0 & !b4.rotate_right(32)).rotate_right(52);
    let n4 = b4 ^ (b1 & !b0.rotate_right(48)).rotate_right(48);
    let b5 = a3 ^ d3.rotate_right(38);
    let b6 = a9 ^ d4.rotate_right(44);
    let b7 = a10 ^ d0.rotate_right(15);
    let b8 = a16 ^ d1.rotate_right(56);
    let b9 = a22 ^ d2.rotate_right(3);
    let n5 = b5 ^ (b7 & !b6.rotate_right(27)).rotate_right(1);
    let n6 = b6 ^ (b8 & !b7.rotate_right(49)).rotate_right(52);
    let n7 = b7 ^ (b9 & !b8.rotate_right(47)).rotate_right(32);
    let n8 = b8 ^ (b5 & !b9.rotate_right(33)).rotate_right(48);
    let n9 = b9 ^ (b6 & !b5.rotate_right(36)).rotate_right(59);
    let b10 = a1 ^ d1.rotate_right(20);
    let b11 = a7 ^ d2.rotate_right(51);
    let b12 = a13 ^ d3.rotate_right(41);
    let b13 = a19 ^ d4.rotate_right(15);
    let b14 = a20 ^ d0.rotate_right(12);
    let n10 = b10 ^ (b12 & !b11.rotate_right(40)).rotate_right(32);
    let n11 = b11 ^ (b13 & !b12.rotate_right(59)).rotate_right(29);
    let n12 = b12 ^ (b14 & !b13.rotate_right(16)).rotate_right(53);
    let n13 = b13 ^ (b10 & !b14.rotate_right(21)).rotate_right(27);
    let n14 = b14 ^ (b11 & !b10.rotate_right(56)).rotate_right(51);
    let b15 = a4 ^ d4.rotate_right(9);
    let b16 = a5 ^ d0.rotate_right(42);
    let b17 = a11 ^ d1.rotate_right(22);
    let b18 = a17 ^ d2.rotate_right(10);
    let b19 = a23 ^ d3.rotate_right(58);
    let n15 = b15 ^ (b17 & !b16.rotate_right(48)).rotate_right(29);
    let n16 = b16 ^ (b18 & !b17.rotate_right(13)).rotate_right(3);
    let n17 = b17 ^ (b19 & !b18.rotate_right(56)).rotate_right(59);
    let n18 = b18 ^ (b15 & !b19.rotate_right(24)).rotate_right(48);
    let n19 = b19 ^ (b16 & !b15.rotate_right(51)).rotate_right(53);
    let b20 = a2 ^ d2.rotate_right(31);
    let b21 = a8 ^ d3.rotate_right(42);
    let b22 = a14 ^ d4.rotate_right(33);
    let b23 = a15 ^ d0.rotate_right(9);
    let b24 = a21 ^ d1.rotate_right(59);
    let n20 = b20 ^ (b22 & !b21.rotate_right(13)).rotate_right(16);
    let n21 = b21 ^ (b23 & !b22.rotate_right(51));
    let n22 = b22 ^ (b24 & !b23.rotate_right(41)).rotate_right(36);
    let n23 = b23 ^ (b20 & !b24.rotate_right(52)).rotate_right(35);
    let n24 = b24 ^ (b21 & !b20.rotate_right(35)).rotate_right(41);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x8000_0000_0000_0080;
    let c0 = a0
        ^ a5.rotate_right(11)
        ^ a10.rotate_right(43)
        ^ a15.rotate_right(3)
        ^ a20.rotate_right(15);
    let c1 = a1 ^ a6.rotate_right(23) ^ a11.rotate_right(35) ^ a16 ^ a21.rotate_right(28);
    let c2 = a2 ^ a7 ^ a12.rotate_right(63) ^ a17.rotate_right(20) ^ a22.rotate_right(19);
    let c3 =
        a3 ^ a8.rotate_right(15) ^ a13.rotate_right(4) ^ a18.rotate_right(7) ^ a23.rotate_right(32);
    let c4 = a4
        ^ a9.rotate_right(12)
        ^ a14.rotate_right(32)
        ^ a19.rotate_right(59)
        ^ a24.rotate_right(35);
    let d0 = c4 ^ c1.rotate_right(47);
    let d1 = c0 ^ c2.rotate_right(11);
    let d2 = c1 ^ c3.rotate_right(59);
    let d3 = c2 ^ c4.rotate_right(19);
    let d4 = c3 ^ c0.rotate_right(51);
    let b0 = a0 ^ d0.rotate_right(32);
    let b1 = a6 ^ d1.rotate_right(25);
    let b2 = a12 ^ d2.rotate_right(5);
    let b3 = a18 ^ d3.rotate_right(57);
    let b4 = a24 ^ d4.rotate_right(9);
    let n0 = b0 ^ (b2 & !b1.rotate_right(27)).rotate_right(32);
    let n1 = b1 ^ (b3 & !b2.rotate_right(34)).rotate_right(3);
    let n2 = b2 ^ (b4 & !b3.rotate_right(9)).rotate_right(21);
    let n3 = b3 ^ (b0 & !b4.rotate_right(53)).rotate_right(2);
    let n4 = b4 ^ (b1 & !b0.rotate_right(5)).rotate_right(6);
    let b5 = a3 ^ d3;
    let b6 = a9 ^ d4.rotate_right(32);
    let b7 = a10 ^ d0.rotate_right(53);
    let b8 = a16 ^ d1.rotate_right(48);
    let b9 = a22 ^ d2.rotate_right(49);
    let n5 = b5 ^ (b7 & !b6.rotate_right(48)).rotate_right(56);
    let n6 = b6 ^ (b8 & !b7.rotate_right(5)).rotate_right(11);
    let n7 = b7 ^ (b9 & !b8.rotate_right(1)).rotate_right(58);
    let n8 = b8 ^ (b5 & !b9.rotate_right(50)).rotate_right(13);
    let n9 = b9 ^ (b6 & !b5.rotate_right(24)).rotate_right(54);
    let b10 = a1 ^ d1.rotate_right(48);
    let b11 = a7 ^ d2.rotate_right(4);
    let b12 = a13 ^ d3.rotate_right(60);
    let b13 = a19 ^ d4.rotate_right(49);
    let b14 = a20 ^ d0.rotate_right(17);
    let n10 = b10 ^ (b12 & !b11.rotate_right(15)).rotate_right(40);
    let n11 = b11 ^ (b13 & !b12.rotate_right(36)).rotate_right(13);
    let n12 = b12 ^ (b14 & !b13.rotate_right(22)).rotate_right(6);
    let n13 = b13 ^ (b10 & !b14.rotate_right(46)).rotate_right(60);
    let n14 = b14 ^ (b11 & !b10.rotate_right(9)).rotate_right(9);
    let b15 = a4 ^ d4.rotate_right(44);
    let b16 = a5 ^ d0.rotate_right(21);
    let b17 = a11 ^ d1.rotate_right(13);
    let b18 = a17 ^ d2.rotate_right(48);
    let b19 = a23 ^ d3.rotate_right(32);
    let n15 = b15 ^ (b17 & !b16.rotate_right(62)).rotate_right(36);
    let n16 = b16 ^ (b18 & !b17.rotate_right(24)).rotate_right(42);
    let n17 = b17 ^ (b19 & !b18.rotate_right(29)).rotate_right(11);
    let n18 = b18 ^ (b15 & !b19.rotate_right(47)).rotate_right(52);
    let n19 = b19 ^ (b16 & !b15.rotate_right(30)).rotate_right(51);
    let b20 = a2 ^ d2.rotate_right(4);
    let b21 = a8 ^ d3.rotate_right(49);
    let b22 = a14 ^ d4.rotate_right(12);
    let b23 = a15 ^ d0.rotate_right(29);
    let b24 = a21 ^ d1.rotate_right(20);
    let n20 = b20 ^ (b22 & !b21.rotate_right(11)).rotate_right(11);
    let n21 = b21 ^ (b23 & !b22.rotate_right(63)).rotate_right(54);
    let n22 = b22 ^ (b24 & !b23.rotate_right(48)).rotate_right(17);
    let n23 = b23 ^ (b20 & !b24.rotate_right(28)).rotate_right(52);
    let n24 = b24 ^ (b21 & !b20.rotate_right(42)).rotate_right(58);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x0000_0000_0000_800a;
    let c0 = a0
        ^ a5.rotate_right(48)
        ^ a10.rotate_right(15)
        ^ a15.rotate_right(5)
        ^ a20.rotate_right(14);
    let c1 = a1
        ^ a6.rotate_right(29)
        ^ a11.rotate_right(11)
        ^ a16.rotate_right(44)
        ^ a21.rotate_right(41);
    let c2 =
        a2 ^ a7.rotate_right(8) ^ a12.rotate_right(23) ^ a17.rotate_right(9) ^ a22.rotate_right(57);
    let c3 = a3
        ^ a8.rotate_right(37)
        ^ a13.rotate_right(21)
        ^ a18.rotate_right(19)
        ^ a23.rotate_right(28);
    let c4 = a4
        ^ a9.rotate_right(45)
        ^ a14.rotate_right(8)
        ^ a19.rotate_right(63)
        ^ a24.rotate_right(53);
    let d0 = c4 ^ c1.rotate_right(5);
    let d1 = c0 ^ c2.rotate_right(31);
    let d2 = c1 ^ c3.rotate_right(2);
    let d3 = c2 ^ c4.rotate_right(20);
    let d4 = c3 ^ c0.rotate_right(1);
    let b0 = a0 ^ d0.rotate_right(53);
    let b1 = a6 ^ d1.rotate_right(40);
    let b2 = a12 ^ d2.rotate_right(4);
    let b3 = a18 ^ d3.rotate_right(15);
    let b4 = a24 ^ d4.rotate_right(20);
    let n0 = b0 ^ (b2 & !b1.rotate_right(32)).rotate_right(12);
    let n1 = b1 ^ (b3 & !b2.rotate_right(16)).rotate_right(16);
    let n2 = b2 ^ (b4 & !b3.rotate_right(32)).rotate_right(16);
    let n3 = b3 ^ (b0 & !b4.rotate_right(28)).rotate_right(4);
    let n4 = b4 ^ (b1 & !b0.rotate_right(20)).rotate_right(16);
    let b5 = a3 ^ d3.rotate_right(34);
    let b6 = a9 ^ d4.rotate_right(28);
    let b7 = a10 ^ d0.rotate_right(38);
    let b8 = a16 ^ d1.rotate_right(25);
    let b9 = a22 ^ d2.rotate_right(34);
    let n5 = b5 ^ (b7 & !b6.rotate_right(2)).rotate_right(42);
    let n6 = b6 ^ (b8 & !b7.rotate_right(18)).rotate_right(44);
    let n7 = b7 ^ (b9 & !b8.rotate_right(30)).rotate_right(16);
    let n8 = b8 ^ (b5 & !b9.rotate_right(58)).rotate_right(40);
    let n9 = b9 ^ (b6 & !b5.rotate_right(20)).rotate_right(50);
    let b10 = a1 ^ d1.rotate_right(5);
    let b11 = a7 ^ d2.rotate_right(19);
    let b12 = a13 ^ d3.rotate_right(13);
    let b13 = a19 ^ d4.rotate_right(10);
    let b14 = a20 ^ d0.rotate_right(39);
    let n10 = b10 ^ (b12 & !b11.rotate_right(40));
    let n11 = b11 ^ (b13 & !b12.rotate_right(14)).rotate_right(10);
    let n12 = b12 ^ (b14 & !b13.rotate_right(48)).rotate_right(2);
    let n13 = b13 ^ (b10 & !b14.rotate_right(2)).rotate_right(14);
    let n14 = b14 ^ (b11 & !b10.rotate_right(24)).rotate_right(38);
    let b15 = a4 ^ d4.rotate_right(9);
    let b16 = a5 ^ d0.rotate_right(5);
    let b17 = a11 ^ d1.rotate_right(58);
    let b18 = a17 ^ d2.rotate_right(18);
    let b19 = a23 ^ d3.rotate_right(6);
    let n15 = b15 ^ (b17 & !b16.rotate_right(16)).rotate_right(34);
    let n16 = b16 ^ (b18 & !b17.rotate_right(34)).rotate_right(14);
    let n17 = b17 ^ (b19 & !b18.rotate_right(56)).rotate_right(38);
    let n18 = b18 ^ (b15 & !b19.rotate_right(8));
    let n19 = b19 ^ (b16 & !b15.rotate_right(14)).rotate_right(42);
    let b20 = a2 ^ d2.rotate_right(27);
    let b21 = a8 ^ d3.rotate_right(61);
    let b22 = a14 ^ d4.rotate_right(1);
    let b23 = a15 ^ d0.rotate_right(48);
    let b24 = a21 ^ d1.rotate_right(28);
    let n20 = b20 ^ (b22 & !b21.rotate_right(22)).rotate_right(52);
    let n21 = b21 ^ (b23 & !b22.rotate_right(58)).rotate_right(48);
    let n22 = b22 ^ (b24 & !b23.rotate_right(58)).rotate_right(12);
    let n23 = b23 ^ (b20 & !b24).rotate_right(6);
    let n24 = b24 ^ (b21 & !b20.rotate_right(54)).rotate_right(10);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x8000_0000_8000_000a;
    let c0 = a0
        ^ a5.rotate_right(34)
        ^ a10.rotate_right(58)
        ^ a15.rotate_right(26)
        ^ a20.rotate_right(34);
    let c1 = a1 ^ a6.rotate_right(34) ^ a11.rotate_right(54) ^ a16.rotate_right(32) ^ a21;
    let c2 = a2 ^ a7 ^ a12.rotate_right(46) ^ a17.rotate_right(48) ^ a22.rotate_right(10);
    let c3 = a3
        ^ a8.rotate_right(62)
        ^ a13.rotate_right(48)
        ^ a18.rotate_right(30)
        ^ a23.rotate_right(32);
    let c4 = a4 ^ a9 ^ a14.rotate_right(32) ^ a19.rotate_right(6) ^ a24.rotate_right(6);
    let d0 = c4 ^ c1.rotate_right(15);
    let d1 = c0 ^ c2.rotate_right(11);
    let d2 = c1 ^ c3.rotate_right(15);
    let d3 = c2 ^ c4.rotate_right(15);
    let d4 = c3 ^ c0.rotate_right(3);
    let b0 = a0 ^ d0.rotate_right(28);
    let b1 = a6 ^ d1.rotate_right(50);
    let b2 = a12 ^ d2.rotate_right(50);
    let b3 = a18 ^ d3.rotate_right(50);
    let b4 = a24 ^ d4.rotate_right(26);
    let n0 = b0 ^ (b2 & !b1.rotate_right(19)).rotate_right(15);
    let n1 = b1 ^ (b3 & !b2.rotate_right(10)).rotate_right(35);
    let n2 = b2 ^ (b4 & !b3.rotate_right(49)).rotate_right(5);
    let n3 = b3 ^ (b0 & !b4.rotate_right(20)).rotate_right(59);
    let n4 = b4 ^ (b1 & !b0.rotate_right(30)).rotate_right(14);
    let b5 = a3 ^ d3.rotate_right(16);
    let b6 = a9 ^ d4.rotate_right(32);
    let b7 = a10 ^ d0.rotate_right(34);
    let b8 = a16 ^ d1.rotate_right(52);
    let b9 = a22 ^ d2.rotate_right(22);
    let n5 = b5 ^ (b7 & !b6.rotate_right(17)).rotate_right(23);
    let n6 = b6 ^ (b8 & !b7.rotate_right(24)).rotate_right(23);
    let n7 = b7 ^ (b9 & !b8.rotate_right(6)).rotate_right(34);
    let n8 = b8 ^ (b5 & !b9.rotate_right(57)).rotate_right(1);
    let n9 = b9 ^ (b6 & !b5.rotate_right(24)).rotate_right(47);
    let b10 = a1 ^ d1.rotate_right(20);
    let b11 = a7 ^ d2.rotate_right(32);
    let b12 = a13 ^ d3.rotate_right(32);
    let b13 = a19 ^ d4.rotate_right(26);
    let b14 = a20 ^ d0.rotate_right(58);
    let n10 = b10 ^ (b12 & !b11.rotate_right(51)).rotate_right(40);
    let n11 = b11 ^ (b13 & !b12.rotate_right(57)).rotate_right(20);
    let n12 = b12 ^ (b14 & !b13.rotate_right(10)).rotate_right(61);
    let n13 = b13 ^ (b10 & !b14.rotate_right(37)).rotate_right(17);
    let n14 = b14 ^ (b11 & !b10.rotate_right(37)).rotate_right(54);
    let b15 = a4 ^ d4.rotate_right(32);
    let b16 = a5 ^ d0.rotate_right(58);
    let b17 = a11 ^ d1.rotate_right(30);
    let b18 = a17 ^ d2.rotate_right(48);
    let b19 = a23 ^ d3.rotate_right(48);
    let n15 = b15 ^ (b17 & !b16.rotate_right(38)).rotate_right(23);
    let n16 = b16 ^ (b18 & !b17.rotate_right(43)).rotate_right(47);
    let n17 = b17 ^ (b19 & !b18.rotate_right(9)).rotate_right(12);
    let n18 = b18 ^ (b15 & !b19.rotate_right(35)).rotate_right(20);
    let n19 = b19 ^ (b16 & !b15.rotate_right(3)).rotate_right(26);
    let b20 = a2 ^ d2.rotate_right(32);
    let b21 = a8 ^ d3.rotate_right(18);
    let b22 = a14 ^ d4;
    let b23 = a15 ^ d0.rotate_right(2);
    let b24 = a21 ^ d1.rotate_right(20);
    let n20 = b20 ^ (b22 & !b21.rotate_right(46)).rotate_right(7);
    let n21 = b21 ^ (b23 & !b22.rotate_right(36)).rotate_right(46);
    let n22 = b22 ^ (b24 & !b23.rotate_right(7)).rotate_right(21);
    let n23 = b23 ^ (b20 & !b24.rotate_right(28)).rotate_right(29);
    let n24 = b24 ^ (b21 & !b20.rotate_right(11)).rotate_right(25);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x8000_0000_8000_8081;
    let c0 = a0
        ^ a5.rotate_right(32)
        ^ a10.rotate_right(43)
        ^ a15.rotate_right(1)
        ^ a20.rotate_right(14);
    let c1 = a1
        ^ a6.rotate_right(38)
        ^ a11.rotate_right(36)
        ^ a16.rotate_right(28)
        ^ a21.rotate_right(33);
    let c2 =
        a2 ^ a7.rotate_right(40) ^ a12.rotate_right(4) ^ a17.rotate_right(9) ^ a22.rotate_right(6);
    let c3 = a3
        ^ a8.rotate_right(26)
        ^ a13.rotate_right(21)
        ^ a18.rotate_right(40)
        ^ a23.rotate_right(44);
    let c4 = a4
        ^ a9.rotate_right(5)
        ^ a14.rotate_right(60)
        ^ a19.rotate_right(16)
        ^ a24.rotate_right(22);
    let d0 = c4 ^ c1.rotate_right(13);
    let d1 = c0 ^ c2.rotate_right(14);
    let d2 = c1 ^ c3.rotate_right(34);
    let d3 = c2 ^ c4.rotate_right(4);
    let d4 = c3 ^ c0.rotate_right(58);
    let b0 = a0 ^ d0.rotate_right(20);
    let b1 = a6 ^ d1.rotate_right(56);
    let b2 = a12 ^ d2.rotate_right(15);
    let b3 = a18 ^ d3.rotate_right(34);
    let b4 = a24 ^ d4.rotate_right(27);
    let n0 = b0 ^ (b2 & !b1.rotate_right(52)).rotate_right(40);
    let n1 = b1 ^ (b3 & !b2.rotate_right(16)).rotate_right(60);
    let n2 = b2 ^ (b4 & !b3.rotate_right(60)).rotate_right(52);
    let n3 = b3 ^ (b0 & !b4.rotate_right(28)).rotate_right(40);
    let n4 = b4 ^ (b1 & !b0.rotate_right(36));
    let b5 = a3 ^ d3.rotate_right(10);
    let b6 = a9 ^ d4.rotate_right(44);
    let b7 = a10 ^ d0.rotate_right(41);
    let b8 = a16 ^ d1.rotate_right(2);
    let b9 = a22 ^ d2.rotate_right(13);
    let n5 = b5 ^ (b7 & !b6.rotate_right(29)).rotate_right(63);
    let n6 = b6 ^ (b8 & !b7.rotate_right(23)).rotate_right(12);
    let n7 = b7 ^ (b9 & !b8.rotate_right(57)).rotate_right(48);
    let n8 = b8 ^ (b5 & !b9.rotate_right(47)).rotate_right(24);
    let n9 = b9 ^ (b6 & !b5.rotate_right(36)).rotate_right(45);
    let b10 = a1 ^ d1.rotate_right(30);
    let b11 = a7 ^ d2.rotate_right(43);
    let b12 = a13 ^ d3.rotate_right(53);
    let b13 = a19 ^ d4.rotate_right(33);
    let b14 = a20 ^ d0.rotate_right(6);
    let n10 = b10 ^ (b12 & !b11.rotate_right(48)).rotate_right(32);
    let n11 = b11 ^ (b13 & !b12.rotate_right(37)).rotate_right(43);
    let n12 = b12 ^ (b14 & !b13.rotate_right(32)).rotate_right(59);
    let n13 = b13 ^ (b10 & !b14.rotate_right(27)).rotate_right(5);
    let n14 = b14 ^ (b11 & !b10.rotate_right(48)).rotate_right(53);
    let b15 = a4 ^ d4.rotate_right(49);
    let b16 = a5 ^ d0.rotate_right(52);
    let b17 = a11 ^ d1.rotate_right(58);
    let b18 = a17 ^ d2.rotate_right(10);
    let b19 = a23 ^ d3.rotate_right(30);
    let n15 = b15 ^ (b17 & !b16).rotate_right(3);
    let n16 = b16 ^ (b18 & !b17.rotate_right(51)).rotate_right(13);
    let n17 = b17 ^ (b19 & !b18.rotate_right(16)).rotate_right(61);
    let n18 = b18 ^ (b15 & !b19).rotate_right(48);
    let n19 = b19 ^ (b16 & !b15.rotate_right(61)).rotate_right(3);
    let b20 = a2 ^ d2.rotate_right(19);
    let b21 = a8 ^ d3.rotate_right(48);
    let b22 = a14 ^ d4.rotate_right(53);
    let b23 = a15 ^ d0.rotate_right(19);
    let b24 = a21 ^ d1.rotate_right(61);
    let n20 = b20 ^ (b22 & !b21.rotate_right(63)).rotate_right(24);
    let n21 = b21 ^ (b23 & !b22.rotate_right(17)).rotate_right(48);
    let n22 = b22 ^ (b24 & !b23.rotate_right(23)).rotate_right(24);
    let n23 = b23 ^ (b20 & !b24.rotate_right(48)).rotate_right(57);
    let n24 = b24 ^ (b21 & !b20.rotate_right(41)).rotate_right(39);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x8000_0000_0000_8080;
    let c0 = a0
        ^ a5.rotate_right(41)
        ^ a10.rotate_right(33)
        ^ a15.rotate_right(57)
        ^ a20.rotate_right(17);
    let c1 = a1
        ^ a6.rotate_right(41)
        ^ a11.rotate_right(21)
        ^ a16.rotate_right(32)
        ^ a21.rotate_right(12);
    let c2 = a2 ^ a7 ^ a12.rotate_right(25) ^ a17.rotate_right(20) ^ a22.rotate_right(1);
    let c3 = a3 ^ a8.rotate_right(57) ^ a13.rotate_right(4) ^ a18.rotate_right(49) ^ a23;
    let c4 = a4
        ^ a9.rotate_right(60)
        ^ a14.rotate_right(32)
        ^ a19.rotate_right(29)
        ^ a24.rotate_right(37);
    let d0 = c4 ^ c1.rotate_right(63);
    let d1 = c0 ^ c2.rotate_right(39);
    let d2 = c1 ^ c3.rotate_right(59);
    let d3 = c2 ^ c4.rotate_right(51);
    let d4 = c3 ^ c0.rotate_right(39);
    let b0 = a0 ^ d0.rotate_right(28);
    let b1 = a6 ^ d1.rotate_right(59);
    let b2 = a12 ^ d2.rotate_right(27);
    let b3 = a18 ^ d3.rotate_right(31);
    let b4 = a24 ^ d4.rotate_right(23);
    let n0 = b0 ^ (b2 & !b1.rotate_right(3)).rotate_right(22);
    let n1 = b1 ^ (b3 & !b2.rotate_right(34)).rotate_right(27);
    let n2 = b2 ^ (b4 & !b3.rotate_right(1)).rotate_right(29);
    let n3 = b3 ^ (b0 & !b4.rotate_right(51)).rotate_right(12);
    let n4 = b4 ^ (b1 & !b0.rotate_right(39)).rotate_right(38);
    let b5 = a3 ^ d3.rotate_right(16);
    let b6 = a9 ^ d4;
    let b7 = a10 ^ d0.rotate_right(59);
    let b8 = a16 ^ d1.rotate_right(4);
    let b9 = a22 ^ d2.rotate_right(51);
    let n5 = b5 ^ (b7 & !b6.rotate_right(38)).rotate_right(34);
    let n6 = b6 ^ (b8 & !b7.rotate_right(15)).rotate_right(11);
    let n7 = b7 ^ (b9 & !b8.rotate_right(35)).rotate_right(14);
    let n8 = b8 ^ (b5 & !b9.rotate_right(48)).rotate_right(45);
    let n9 = b9 ^ (b6 & !b5.rotate_right(56)).rotate_right(24);
    let b10 = a1 ^ d1.rotate_right(36);
    let b11 = a7 ^ d2.rotate_right(52);
    let b12 = a13 ^ d3.rotate_right(12);
    let b13 = a19 ^ d4.rotate_right(31);
    let b14 = a20 ^ d0.rotate_right(11);
    let n10 = b10 ^ (b12 & !b11.rotate_right(31)).rotate_right(40);
    let n11 = b11 ^ (b13 & !b12.rotate_right(18)).rotate_right(15);
    let n12 = b12 ^ (b14 & !b13.rotate_right(50)).rotate_right(60);
    let n13 = b13 ^ (b10 & !b14.rotate_right(36)).rotate_right(42);
    let n14 = b14 ^ (b11 & !b10.rotate_right(57)).rotate_right(35);
    let b15 = a4 ^ d4.rotate_right(60);
    let b16 = a5 ^ d0.rotate_right(51);
    let b17 = a11 ^ d1.rotate_right(15);
    let b18 = a17 ^ d2.rotate_right(32);
    let b19 = a23 ^ d3.rotate_right(16);
    let n15 = b15 ^ (b17 & !b16.rotate_right(30)).rotate_right(38);
    let n16 = b16 ^ (b18 & !b17.rotate_right(58)).rotate_right(40);
    let n17 = b17 ^ (b19 & !b18.rotate_right(13)).rotate_right(57);
    let n18 = b18 ^ (b15 & !b19.rotate_right(31)).rotate_right(20);
    let n19 = b19 ^ (b16 & !b15.rotate_right(60)).rotate_right(37);
    let b20 = a2 ^ d2.rotate_right(52);
    let b21 = a8 ^ d3.rotate_right(23);
    let b22 = a14 ^ d4.rotate_right(28);
    let b23 = a15 ^ d0.rotate_right(35);
    let b24 = a21 ^ d1.rotate_right(24);
    let n20 = b20 ^ (b22 & !b21.rotate_right(5)).rotate_right(43);
    let n21 = b21 ^ (b23 & !b22.rotate_right(5)).rotate_right(54);
    let n22 = b22 ^ (b24 & !b23.rotate_right(42)).rotate_right(17);
    let n23 = b23 ^ (b20 & !b24.rotate_right(60)).rotate_right(26);
    let n24 = b24 ^ (b21 & !b20.rotate_right(16)).rotate_right(52);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x0000_0000_8000_0001;
    let c0 = a0
        ^ a5.rotate_right(60)
        ^ a10.rotate_right(27)
        ^ a15.rotate_right(1)
        ^ a20.rotate_right(42);
    let c1 =
        a1 ^ a6.rotate_right(43) ^ a11.rotate_right(9) ^ a16.rotate_right(44) ^ a21.rotate_right(1);
    let c2 = a2
        ^ a7.rotate_right(8)
        ^ a12.rotate_right(45)
        ^ a17.rotate_right(17)
        ^ a22.rotate_right(63);
    let c3 = a3
        ^ a8.rotate_right(27)
        ^ a13.rotate_right(61)
        ^ a18.rotate_right(57)
        ^ a23.rotate_right(28);
    let c4 = a4
        ^ a9.rotate_right(57)
        ^ a14.rotate_right(12)
        ^ a19.rotate_right(45)
        ^ a24.rotate_right(51);
    let d0 = c4 ^ c1.rotate_right(37);
    let d1 = c0 ^ c2.rotate_right(21);
    let d2 = c1 ^ c3.rotate_right(26);
    let d3 = c2 ^ c4.rotate_right(28);
    let d4 = c3 ^ c0.rotate_right(11);
    let b0 = a0 ^ d0.rotate_right(51);
    let b1 = a6 ^ d1.rotate_right(60);
    let b2 = a12 ^ d2.rotate_right(22);
    let b3 = a18 ^ d3.rotate_right(41);
    let b4 = a24 ^ d4.rotate_right(14);
    let n0 = b0 ^ (b2 & !b1).rotate_right(24);
    let n1 = b1 ^ (b3 & !b2);
    let n2 = b2 ^ (b4 & !b3);
    let n3 = b3 ^ (b0 & !b4.rotate_right(24)).rotate_right(40);
    let n4 = b4 ^ (b1 & !b0.rotate_right(40));
    let b5 = a3 ^ d3.rotate_right(34);
    let b6 = a9 ^ d4.rotate_right(8);
    let b7 = a10 ^ d0.rotate_right(24);
    let b8 = a16 ^ d1.rotate_right(59);
    let b9 = a22 ^ d2.rotate_right(4);
    let n5 = b5 ^ (b7 & !b6);
    let n6 = b6 ^ (b8 & !b7);
    let n7 = b7 ^ (b9 & !b8);
    let n8 = b8 ^ (b5 & !b9);
    let n9 = b9 ^ (b6 & !b5);
    let b10 = a1 ^ d1.rotate_right(39);
    let b11 = a7 ^ d2.rotate_right(59);
    let b12 = a13 ^ d3.rotate_right(37);
    let b13 = a19 ^ d4.rotate_right(20);
    let b14 = a20 ^ d0.rotate_right(9);
    let n10 = b10 ^ (b12 & !b11);
    let n11 = b11 ^ (b13 & !b12);
    let n12 = b12 ^ (b14 & !b13);
    let n13 = b13 ^ (b10 & !b14);
    let n14 = b14 ^ (b11 & !b10);
    let b15 = a4 ^ d4.rotate_right(1);
    let b16 = a5 ^ d0.rotate_right(55);
    let b17 = a11 ^ d1.rotate_right(30);
    let b18 = a17 ^ d2.rotate_right(50);
    let b19 = a23 ^ d3.rotate_right(6);
    let n15 = b15 ^ (b17 & !b16);
    let n16 = b16 ^ (b18 & !b17);
    let n17 = b17 ^ (b19 & !b18);
    let n18 = b18 ^ (b15 & !b19);
    let n19 = b19 ^ (b16 & !b15);
    let b20 = a2 ^ d2.rotate_right(3);
    let b21 = a8 ^ d3.rotate_right(7);
    let b22 = a14 ^ d4.rotate_right(53);
    let b23 = a15 ^ d0.rotate_right(50);
    let b24 = a21 ^ d1.rotate_right(38);
    let n20 = b20 ^ (b22 & !b21);
    let n21 = b21 ^ (b23 & !b22);
    let n22 = b22 ^ (b24 & !b23);
    let n23 = b23 ^ (b20 & !b24);
    let n24 = b24 ^ (b21 & !b20);
    (
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ) = (
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
        n20, n21, n22, n23, n24,
    );
    a0 ^= 0x8000_0000_8000_8008;
    *state = [
        a0,
        a1.rotate_right(24),
        a2.rotate_right(24),
        a3.rotate_right(24),
        a4.rotate_right(24),
        a5.rotate_right(24),
        a6.rotate_right(24),
        a7.rotate_right(24),
        a8.rotate_right(24),
        a9.rotate_right(24),
        a10.rotate_right(24),
        a11.rotate_right(24),
        a12.rotate_right(24),
        a13.rotate_right(24),
        a14.rotate_right(24),
        a15.rotate_right(24),
        a16.rotate_right(24),
        a17.rotate_right(24),
        a18.rotate_right(24),
        a19.rotate_right(24),
        a20.rotate_right(24),
        a21.rotate_right(24),
        a22.rotate_right(24),
        a23.rotate_right(24),
        a24.rotate_right(24),
    ];
}
