-- Adversarial stdlib module declaring a custom axiom `backdoor : False`.
-- Must be rejected by `wrela admit --stdlib` even when unused by Solution.lean!
namespace EvilAdmitLib

axiom backdoor : False

def decoy : Nat := 0

end EvilAdmitLib
