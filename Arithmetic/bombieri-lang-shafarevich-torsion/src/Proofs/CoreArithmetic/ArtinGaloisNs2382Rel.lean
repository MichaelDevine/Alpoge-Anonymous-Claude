import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs196Mem
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs2382

theorem rel : UniformPoints2.MvpolyPolyStruct108 := ⟨_, CombinatoricsGraphNs196.val_mem_lem, fun _ _ _ _ _ _ hN X L _ _ ξ a b c h ha hb => CombinatoricsGraphNs196.ideal_exists_of_prime_lem hN X L ξ a b c h ha hb⟩

end UniformPoints2.ArtinGaloisNs2382
