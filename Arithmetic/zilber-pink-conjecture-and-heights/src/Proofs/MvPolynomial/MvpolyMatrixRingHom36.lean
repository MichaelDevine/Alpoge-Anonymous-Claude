import Proofs.MvPolynomial.MvpolyMatrixIdealEq7
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal5
import Proofs.Matrix.MatrixIdealLocalRing5
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.X
open Matrix AuxStruct54 K aux_sym_6424 MvPolynomial
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121 Over)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L L' N d : ℕ} {a a' : AuxStruct121 e.w 𝒞 e.s L}
  {b b' : AuxStruct121 e.w 𝒞 e.s L'} {κ κ' : aux_sym_5046 D.n (aux_sym_1633 p)} {A B : Type} [CommRing A] [CommRing B] {j : e.W →+* A} {x : a.R →+* A}
  {x' : a'.R →+* A} {Γ : aux_sym_5046 e.s.N A} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
  {α α' : aux_sym_5046 D.n ℚ}
variable (h3 : 3 < p) (m : κ ∈ aux_sym_8795 D p 3) (m' : κ' ∈ aux_sym_8795 D p 3) (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (aux_sym_2187 : 3 ∣ L') (h : aux_sym_10430 D D d α)
  (h' : aux_sym_10430 D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α') (t : κ' * aux_sym_4055 p α = aux_sym_4055 p α' * κ)
include h3 m m' c l aux_sym_2187 h h' o o' t
omit h3 m m' c l aux_sym_2187 h h' o o' t
theorem aux_lem_10434 : ringHomCoprimeDef_2 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( aux_lt_lem_1008.mono fun _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ β => ⟨aux_lem_15158 β, aux_sym_1379 β, fun s r h i f t =>
  aux_lem_2370 s r i _ (aux_eq_lem_13763 β f ▸ h i f t)⟩, fun h => ⟨fun _ _ β => aux_lem_25266 β h, fun P => ⟨aux_lem_24526 P h, aux_lem_12445 (aux_lem_24526 P h)⟩,
    fun _ c => aux_lem_19565 c h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m' c l aux_sym_2187 m k k' o o' t => aux_lem_24945 h3 m m' c l aux_sym_2187 k k' o o' t h⟩⟩)
end aux_sym_6671.aux_sym_4504.X
