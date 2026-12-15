import Proofs.ArtinGalois.CoreArithmeticNs1384ArtinGalois944
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois1436
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1352

namespace CoreArithmeticNs2522.Closed2

def CoreArithmeticNs3170 (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def wittSubspaceDef_390 (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

open CoreArithmeticNs120 in
def IsCoreArithmeticLePred468 : Prop := ∀ G, CoreArithmeticNs3170 G →
  (∀ g d k, coreArithmeticDef_1784 G (wittSubspaceDef_390 G) (g, d, k) ≤ jump^[2] G (g + d + k)) ∧
  (∀ g d, torsionBound G (wittSubspaceDef_390 G) g d ≤ jump^[2] G (g + d)) ∧
  (∀ b n, let S := abelianHeightsDef_378 b n (artinGaloisDef_182 G (wittSubspaceDef_390 G) b)
    (abelianHeightsDef_578 b S).factorial + abelianHeightsDef_748 b n S + abelianHeightsDef_838 b n S +
      CoreArithmeticNs1384.artinGaloisDef_944 G (wittSubspaceDef_390 G) b n ≤ jump^[2] G (b + n)) ∧
  (∀ g k N n, artinGaloisDef_1436 G (wittSubspaceDef_390 G) g k N n ≤ jump^[2] G (g + k + N + n)) ∧
  ∀ e C : ℕ → ℕ → ℕ, (∀ k n, e k n ≤ G (k + n)) → (∀ k n, C k n ≤ G (k + n)) →
    ∀ g N d, coreArithmeticDef_522 e C g N d ≤ jump^[2] G (g + N + d)

end CoreArithmeticNs2522.Closed2
