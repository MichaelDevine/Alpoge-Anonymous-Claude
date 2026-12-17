import Proofs.MvPolynomial.MvpolyMatrixDetNeZero10
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.MvPolynomial.MvpolyPolyLaurent12
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_1455
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A AuxStruct54 MvPolynomial
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 auxDef_12172 aux_sym_3127 AuxNs2220)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L M N d k : ℕ} {a a' : aux_sym_9729 e L}
  {P B K : Type} [CommRing P] [CommRing B] {𝓗 : Set (aux_sym_5046 D.n ℚ)} {ι : a.R →+* B} {ι' : a'.R →+* B} {ω : B} {ζ : e.w.V} {c : aux_sym_5046 e.s.N B}
  {α : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} {E E' : AuxStruct153 e} {κ : aux_sym_5046 D.n (aux_sym_1633 p)}
section
variable {j : e.W →+* P} {u : a.R → P} {u' : a'.R → P} {G Γ : aux_sym_5046 e.s.N P} (T : aux_sym_3127 a a' 𝓗 B ι ι' ω ζ k c)
include T
end
section
variable (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : aux_sym_5046 e.s.N P)
end
variable {a a' : aux_sym_9729 e (3 * M)} (aux_sym_3979 : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _)
include aux_sym_3979 m m'
omit aux_sym_3979 m m' in
theorem aux_lem_19616 : ringHomDef_148 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ aux_sym_3979 _ m _ m' _ _ => ⟨fun _ _ _ => ⟨fun h =>
    let ⟨α, y, _, t⟩ := aux_sym_9845 aux_sym_3979 m m' False fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim; ⟨α, y, t⟩, fun h =>
    let ⟨α, y, v, t⟩ := aux_sym_9845 aux_sym_3979 m m' True fun f u => h f fun α y ζ ζ' Γ' v => u α y ζ ζ' Γ' fun _ => v; ⟨α, y, v trivial, t⟩⟩,
    aux_sym_299 aux_sym_3979 m m'⟩⟩
end aux_sym_6671.aux_sym_6390.aux_sym_1455
