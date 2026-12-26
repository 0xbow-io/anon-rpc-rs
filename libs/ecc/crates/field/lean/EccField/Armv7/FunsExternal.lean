/-
The functions the 32-bit ARM extraction leaves external are the host extraction's
(`EccField.Funs`): none has a `#[cfg]` of its own, so both targets compile the same code, and
inside the namespace `ecc_field.armv7` each name resolves to the host's definition.
-/
module
public import Aeneas
public import EccField.Armv7.Types
public import EccField.Funs
