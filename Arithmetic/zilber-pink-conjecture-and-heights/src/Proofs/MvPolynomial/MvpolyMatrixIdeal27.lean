import Proofs.MvPolynomial.MvpolyMatrixDetExists8
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealRingHom6
import Proofs.Matrix.MatrixIdealLocalRing6
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.N
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_4504.K aux_sym_4504.A
open AuxStruct54 hiding mk
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over)
open MvPolynomial (eval₂Hom)
open Ideal.Quotient (mk)
section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U : aux_sym_8950 p W m} {H : aux_sym_7836.AuxNs4060 n l} {μ : Fin l → ℤ} {g g' G G' : aux_sym_5046 n A}
end
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L L' L'' d j N : ℕ} {a a' : aux_sym_9729 e L} {b b' : aux_sym_9729 e L'} {c : aux_sym_9729 e L''}
  {α α' β β' : aux_sym_5046 D.n ℚ} {U : aux_sym_1547 e} {A : Type} [CommRing A] {y y' y'' : aux_sym_3583 D.n ℝ} {k k' : aux_sym_5046 D.n (aux_sym_1633 p)} {E E' : AuxStruct153 e}
  {ξ : a.R →+* e.w.V} {aux_sym_444 : a'.R →+* e.w.V} {Γ : aux_sym_5046 e.s.N e.w.V} {η : b.R →+* a.R} {η' : b'.R →+* a'.R}
  {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
variable (κ : X.AuxStruct224 e) (aux_sym_2187 : 3 ∣ L)
include κ aux_sym_2187
omit aux_sym_2187
variable (ha : a ∈ e.𝒜 L)
include ha
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g β)
include hb o
omit o
variable (ha' : a' ∈ e.𝒜 L) (hb' : b' ∈ e.𝒜 L') (aux_sym_7858 : mvpolyDetRingHomDef) {x : a.R →+* U.S} {x' : a'.R →+* U.S} {G : aux_sym_5046 e.s.N U.S}
include ha' hb' aux_sym_7858 aux_sym_2187
omit κ ha hb ha' hb' aux_sym_7858 aux_sym_2187
theorem aux_lem_24592 (aux_sym_7314 : auxDef_6781) (aux_sym_10091 : aux_sym_8415) (e1 : auxDef_12116) (e2 : auxDef_13114) (aux_sym_7858 : mvpolyDetRingHomDef) (aux_sym_8571 : auxDef_13442) (aux_sym_2827 : ringHomDef_26) : auxDef_3472 := aux_sym_6671.aux_sym_4504.AuxNs5550.up (
  (((aux_lem_14530 aux_sym_7314).aux_decl_400 (Q := fun {D _ _ _} _ => aux_sym_6671.E.AuxStruct65 D) (of_prime_lem_150 fun D _ _ _ e s _ => (aux_sym_8571 D _ s e.aux_sym_7269).1)).aux_decl_400 aux_sym_2827).mono
    fun {D _ p _} e ⟨⟨κ, aux_sym_6833⟩, aux_sym_2827⟩ N α y β β' α' ⟨_, M₀, c₀, b, hb, b', hb', U, x, x', Γ, fa, z, s, t⟩ ⟨d, cd, h⟩ ⟨d', h_step_32550, h'⟩ r r'
      M aux_sym_3979 a ha a' ha' ξ aux_sym_444 E E' u u' => by
  obtain ⟨d, cd, h, h'⟩ : ∃ d, Nat.Coprime d p ∧ aux_sym_10430 D D d β ∧ aux_sym_10430 D D d β' :=
    ⟨_, cd.mul_left h_step_32550, X.aux_lem_17577 h h'.1, mul_comm d' d ▸ X.aux_lem_17577 h' h.1⟩
  obtain ⟨L, aux_sym_9065, l, l'⟩ : ∃ L, Nat.Coprime L p ∧ 3 * M₀ ∣ 3 * L ∧ M * d ^ 2 ∣ L :=
    ⟨_, c₀.mul_left (aux_sym_3979.mul_left (cd.pow_left 2)), mul_dvd_mul_left 3 (dvd_mul_right _ _), dvd_mul_left _ _⟩
  rw [← aux_lem_12298, r, aux_lem_12298] at u'
  obtain rfl : β' * α * β⁻¹ = α' := by rw [← r, mul_assoc, aux_eq_lem_8832 h, mul_one]
  obtain ⟨r, -, _, _, v, v', -⟩ := id t
  obtain ⟨c, m, η, g, θ, f, ζ, _, o, q, s₁, rfl, v⟩ := aux_sym_5928 κ (ξ := z.comp x) hb ha aux_sym_3979 cd h aux_sym_9065 l l' v u
  obtain ⟨c', m', η', g', θ', f', ζ', _, o', q', s₂, rfl, v'⟩ := aux_sym_5928 κ (ξ := z.comp x') hb' ha' aux_sym_3979 cd h' aux_sym_9065 l l' v' u'
  obtain ⟨T, π, x₁, x₂, w, hm, aux_sym_3558, k₁, k₂, rfl, rfl, rfl⟩ : ∃ (T : aux_sym_1547 e) (π : _) (x₁ : c.R →+* T.S) (x₂ : c'.R →+* T.S) (w : T.S →+* e.W),
      aux_sym_10576 U T π ∧ T.aux_sym_9049 ∧ π.comp x = x₁.comp η ∧ π.comp x' = x₂.comp η' ∧ w.comp π = z ∧ w.comp x₁ = ζ ∧ w.comp x₂ = ζ' := by
    obtain ⟨T₁, π₁, x₁, w₁, h1, -, aux_sym_5336, rfl, rfl⟩ := ext κ m hb o aux_sym_10091 e1 x z ζ s₁
    obtain ⟨T, π, x₂, w, h2, aux_sym_3558, aux_sym_5555, rfl, rfl⟩ := ext κ m' hb' o' aux_sym_10091 e1 (π₁.comp x') w₁ ζ' s₂
    exact ⟨T, _, π.comp x₁, x₂, w, h1.comp h2, aux_sym_3558, congrArg π.comp aux_sym_5336.symm, aux_sym_5555.symm, rfl, rfl, rfl⟩
  have s : w ∈ T.aux_sym_4509 := (hm.aux_sym_4775 w).symm.trans s
  have fa := (aux_sym_2827 M₀ c₀ b hb b' hb' N _ U x x' Γ fa).2.2.2.2.2.1 T π hm
  change AuxNs2322 e N b b' _ α y ((e.ι.comp w).comp (π.comp x)) ((e.ι.comp w).comp (π.comp x')) ((Γ.map π).map (e.ι.comp w)) at t
  rw [k₁, k₂] at fa t
  have aux_sym_2187 := dvd_mul_right 3 L
  have l' : 3 * M * d ^ 2 ∣ 3 * L := by rw [mul_assoc]; exact mul_dvd_mul_left 3 l'
  have := NeZero.of_pos (Nat.mul_pos three_pos (X.aux_lem_13786 aux_sym_9065))
  obtain ⟨_, aux_sym_4369, k, fa⟩ := eval_exists_of_ring_hom_lem κ aux_sym_2187 m hb m' hb' aux_sym_7858 (dvd_mul_right _ _) o o' aux_sym_3558 fa fun z j =>
    ⟨exists_of_ring_hom_lem_7 κ m e1 e2 aux_sym_7858 aux_sym_3558 s v z j, exists_of_ring_hom_lem_7 κ m' e1 e2 aux_sym_7858 aux_sym_3558 s v' z j⟩
  have t := aux_lem_17054 κ aux_sym_2187 o o' (dvd_mul_right _ _) v v' t aux_sym_6933 (aux_decl_370 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)
  obtain ⟨_, _, -, t'⟩ := (aux_sym_2827 L aux_sym_9065 c m c' m' N _ _ _ _ _ fa).2.2.2.2.1 _ (aux_decl_349 s)
  obtain ⟨_, e', t', -⟩ := aux_eq_lem_8833 t' v v'
  obtain rfl := aux_eq_lem_4562 κ aux_sym_2187 aux_sym_6833 t t' e'
  obtain ⟨_, _, fa⟩ := eval_exists_of_coprime_lem κ aux_sym_2187 m ha m' ha' aux_sym_7858 cd l' h h' q q' r r' fa t'.2.1
  exact ⟨_, _, _, _, fa, w, s, rfl, rfl, aux_lem_27924 κ aux_sym_2187 cd l' h h' q q' r r' t aux_sym_6933 (aux_decl_370 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)⟩)
end aux_sym_6671.aux_sym_6390.N
