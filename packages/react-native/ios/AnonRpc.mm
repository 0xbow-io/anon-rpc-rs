// The AnonRpc TurboModule: forwards each call to AnonRpcBridge, which uses
// the public AnonRpc Swift SDK.

#import <AnonRpcSpec/AnonRpcSpec.h>
#import <React/RCTBridgeModule.h>

#if __has_include(<AnonRpcReactNative/AnonRpcReactNative-Swift.h>)
#import <AnonRpcReactNative/AnonRpcReactNative-Swift.h>
#else
#import "AnonRpcReactNative-Swift.h"
#endif

@interface AnonRpc : NativeAnonRpcSpecBase <NativeAnonRpcSpec>
@end

@implementation AnonRpc {
  AnonRpcBridge *_bridge;
}

RCT_EXPORT_MODULE(AnonRpc)

- (instancetype)init
{
  if (self = [super init]) {
    _bridge = [AnonRpcBridge new];
    __weak AnonRpc *weakSelf = self;
    _bridge.emitProviderRequest = ^(NSDictionary *request) {
      [weakSelf emitOnProviderRequest:request];
    };
  }
  return self;
}

static void (^Resolver(RCTPromiseResolveBlock resolve))(id)
{
  return ^(id result) { resolve(result); };
}

static void (^Rejecter(RCTPromiseRejectBlock reject))(NSString *, NSString *)
{
  return ^(NSString *code, NSString *message) { reject(code, message, nil); };
}

- (void)createTor:(double)workerId
         stateDir:(NSString *)stateDir
         cacheDir:(NSString *)cacheDir
          resolve:(RCTPromiseResolveBlock)resolve
           reject:(RCTPromiseRejectBlock)reject
{
  [_bridge createTor:(NSInteger)workerId
            stateDir:stateDir
            cacheDir:cacheDir
             resolve:Resolver(resolve)
              reject:Rejecter(reject)];
}

- (void)createFromAddress:(double)workerId
                  address:(NSString *)address
               configJson:(NSString *)configJson
               storageDir:(NSString *)storageDir
     allowPrivateNetworks:(BOOL)allowPrivateNetworks
                  resolve:(RCTPromiseResolveBlock)resolve
                   reject:(RCTPromiseRejectBlock)reject
{
  [_bridge createFromAddress:(NSInteger)workerId
                     address:address
                  configJson:configJson
                  storageDir:storageDir
        allowPrivateNetworks:allowPrivateNetworks
                     resolve:Resolver(resolve)
                      reject:Rejecter(reject)];
}

- (void)createFromBundle:(double)workerId
            bundleBase64:(NSString *)bundleBase64
              configJson:(NSString *)configJson
              storageDir:(NSString *)storageDir
    allowPrivateNetworks:(BOOL)allowPrivateNetworks
                 resolve:(RCTPromiseResolveBlock)resolve
                  reject:(RCTPromiseRejectBlock)reject
{
  [_bridge createFromBundle:(NSInteger)workerId
               bundleBase64:bundleBase64
                 configJson:configJson
                 storageDir:storageDir
       allowPrivateNetworks:allowPrivateNetworks
                    resolve:Resolver(resolve)
                     reject:Rejecter(reject)];
}

- (void)ready:(double)workerId resolve:(RCTPromiseResolveBlock)resolve reject:(RCTPromiseRejectBlock)reject
{
  [_bridge ready:(NSInteger)workerId resolve:Resolver(resolve) reject:Rejecter(reject)];
}

- (void)fetch:(double)workerId
        callId:(double)callId
      headJson:(NSString *)headJson
    bodyBase64:(NSString *)bodyBase64
       resolve:(RCTPromiseResolveBlock)resolve
        reject:(RCTPromiseRejectBlock)reject
{
  [_bridge fetch:(NSInteger)workerId
          callId:(NSInteger)callId
        headJson:headJson
      bodyBase64:bodyBase64
         resolve:Resolver(resolve)
          reject:Rejecter(reject)];
}

- (void)acceptLog:(double)workerId
           callId:(double)callId
          resolve:(RCTPromiseResolveBlock)resolve
           reject:(RCTPromiseRejectBlock)reject
{
  [_bridge acceptLog:(NSInteger)workerId callId:(NSInteger)callId resolve:Resolver(resolve) reject:Rejecter(reject)];
}

- (void)cancel:(double)callId
{
  [_bridge cancel:(NSInteger)callId];
}

- (void)close:(double)workerId
{
  [_bridge close:(NSInteger)workerId];
}

- (void)respondProvider:(double)workerId requestId:(double)requestId responseJson:(NSString *)responseJson
{
  [_bridge respondProvider:(NSInteger)workerId requestId:(NSInteger)requestId responseJson:responseJson];
}

- (std::shared_ptr<facebook::react::TurboModule>)getTurboModule:
    (const facebook::react::ObjCTurboModule::InitParams &)params
{
  return std::make_shared<facebook::react::NativeAnonRpcSpecJSI>(params);
}

@end
