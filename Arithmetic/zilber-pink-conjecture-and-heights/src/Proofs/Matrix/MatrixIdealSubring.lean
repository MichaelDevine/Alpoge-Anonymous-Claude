import Proofs.Matrix.MatrixDetIdealEq8
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.MvPolynomial.MvpolyPolyLaurent12
import Proofs.Matrix.MatrixRingHomPrime2
import Proofs.Matrix.MatrixIdealRingHom6
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_6650
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54 MvPowerSeries
open Lie (AuxNs120)
open aux_sym_7836 (AuxNs4060)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open Ideal (mem_span_singleton)
variable {p : ℕ} {A : Type} [CommRing A]
section
variable {n l N : ℕ} {H : AuxNs4060 n l} {μ ν : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {g u x : aux_sym_5046 n A}
end
def subringDef_25 : Prop := AuxNs6407 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 2)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {p} e _ => (∀ g ∈ aux_sym_5566.G e.H (aux_sym_5566.aux_sym_1389 ⊤ e.μ) (⊤ : Subring e.W), AuxNs120 e.H.L g) ∧
  (∀ g ∈ aux_sym_7044 e.H e.μ e.ringHomDef_149, ∃ g' ∈ aux_sym_7044 e.H e.μ e.ringHomDef_149, g * g' = 1) ∧ ∀ N, ∀ x ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N, aux_sym_10408 p e.H ⊤ (2 * N) x ∧ AuxNs6441 e.H e.μ x
theorem aux_lem_4660 (w : auxDef_6781) (rel : aux_sym_5566.subringDef_24) : subringDef_25 := fun s => (rel _ _ s.H s.hH.1).aux_lem_508 fun c h => ⟨h.1, fun p e u l => by
  subst u
  obtain ⟨a, b, k⟩ := Nat.Coprime.cast (R := e.W) (e.v.hp.1.coprime_factorial_of_lt l)
  obtain ⟨d, o⟩ := (isUnit_of_mul_isUnit_right (aux_lem_11361 (aux_sym_8840 w e).2.1.2 isUnit_one ⟨-a, by linear_combination k⟩ :
    IsUnit (b * c.factorial))).exists_left_inv
  have r := (h.2 (aux_sym_5566.aux_sym_1389 ⊤ e.μ) e.W ⊤ ⟨d, trivial, o⟩).2.1
  refine ⟨fun g m => (r g m).1, fun g m => (r g m.1).2.2.imp fun g' q => ⟨⟨q.1, (r g m.1).1.1.mul_left_cancel ?_⟩, q.2⟩, ?_⟩
  · rw [q.2, ← m.2, ← Matrix.map_mul, q.2, Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro N _ ⟨ν, g, m, q, rfl⟩
    exact ⟨aux_lem_9223 (aux_lem_935 (aux_sym_8164 e.toAuxStruct242) q) (aux_lem_9638 (aux_decl_274 (r g m.1).1)), aux_sym_3805 (aux_lem_29681 _) (aux_lem_19411 m.1)⟩⟩
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {α β : aux_sym_5046 D.n ℚ} {d k M N : ℕ}
def auxDef_4943 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 22)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => ∀ N, ringHomDef_123 e (4 * N + 1) fun {L _ U _} I => U.aux_sym_9049 → ∀ n ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N,
  ∃ a' ∈ e.𝒜 L, ∃ κ ∈ aux_sym_8795 D p 3, U.aux_sym_10647 {z | ∃ x' g, AuxNs120 e.H.L g ∧ ringHomDef_130 N a' κ (z.comp I.x) x' (g * n * I.e.map z)}
theorem aux_sym_8144 (w : auxDef_6781) (aux_sym_7331 : subringDef_25) (aux_sym_638 : auxDef_7714) (aux_sym_6690 : auxDef_3143) (aux_sym_8744 : coprimeDef_27) : auxDef_4943 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( aux_lem_13796 (aux_lem_19660 aux_sym_7331) <| aux_lem_13796 aux_sym_638 <| aux_lem_13796 aux_sym_6690 <| aux_lem_13796 aux_sym_8744 <|
    of_prime_lem_150 fun D C p _ e _ h3 _ aux_sym_8744 _ aux_sym_6690 _ ⟨E₀, aux_sym_638⟩ _ aux_sym_7331 N M c a m U φ I l nb aux_sym_3558 _ ⟨ν, g₀, m₀, hν, en⟩ => by
  subst en
  obtain ⟨g₁, m₁, i₁⟩ := aux_sym_7331.2.1 g₀ m₀
  obtain ⟨𝓕, f1, f2, aux_sym_2616⟩ := e.fld_1150.fin M c
  obtain ⟨κ, aux_sym_5336, aux_sym_5555⟩ := aux_sym_205 (p := p) D (3 * M) (2 * N)
  haveI := f2.to_subtype
  haveI : NeZero (3 * M) := ⟨fun z => by
    obtain rfl : M = 0 := by omega
    simp at c; omega⟩
  refine (aux_sym_6291 aux_sym_3558 (aux_sym_6690 _ E₀ aux_sym_638 M c a m U φ I l nb g₁ m₁) (fun i : ↥𝓕 × aux_sym_5046 D.n (ZMod (3 * M)) => {z | ∃ x' g, AuxNs120 e.H.L g ∧
    ringHomDef_130 N i.1.1 (κ i.2) (z.comp I.x) x' (g * (aux_sym_2809 p e.H e.μ N ν e.W * g₀) * I.e.map z)}) ?_).elim fun i h => ⟨i.1, f1 i.1.2, _, aux_sym_5336 i.2, h⟩
  rintro z - ⟨-, β, E, ε, ⟨d, cd, hb⟩, u, aux_sym_755, cp⟩
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := aux_sym_638
  obtain ⟨τ, s, hs, ⟨h, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩, v⟩ := f.ty2 N ν hν
  have k := aux_lem_5129 (aux_lem_5129 aux_sym_6212 (aux_lem_9974 f.del.1 f.del.2 N).1) (aux_lem_33225 hb)
  obtain ⟨d', β', h_step_32550, hb', aux_sym_5702⟩ := (aux_sym_8744.2.2.1 _ (aux_mem_lem_2260 k)).2
  rw [aux_eq_lem_13502 hb', ← aux_eq_lem_7517] at aux_sym_5702
  replace hb' := aux_lem_33225 hb'
  generalize β'⁻¹ = β' at hb' aux_sym_5702
  have aux_sym_2799 : β' * (τ * e.δ ^ N * β⁻¹) * β = β' * (τ * e.δ ^ N) := by rw [mul_assoc, mul_assoc, aux_eq_lem_14076 hb, mul_one]
  have ha : aux_sym_10430 D D (p ^ (2 * N)) _ := aux_lem_2171 (h_step_32550.mul_left cd) (by convert aux_lem_5129 hb' k using 1; ring) aux_sym_5702
  generalize β' * (τ * e.δ ^ N * β⁻¹) = α at aux_sym_2799 ha aux_sym_5702
  obtain ⟨a', m', aux_sym_444, E', u'⟩ := aux_sym_2616 _ (e.aux_sym_2926 _ _ _ ha (aux_lem_8419 u))
  obtain ⟨i, hi⟩ := aux_sym_5555 α ha aux_sym_5702
  obtain ⟨x, ε₀, -, e2, -, aux_sym_7858, -⟩ := r M c a m β _ E ⟨d, cd, hb⟩ u
  obtain rfl : ε₀ = ε := Matrix.map_injective (e.w.V.subtype_injective.comp (aux_injective_lem_273 e.toLoc)) (eq_of_complex_lem_511 u (show aux_sym_4323 e ε₀ * E = aux_sym_4323 e ε * E by
    simpa only [Matrix.mul_assoc, aux_eq_lem_4216 hb, Matrix.mul_one] using congrArg (fun x : AuxStruct153 e => x * aux_decl_38 β⁻¹) (aux_sym_7858.trans aux_sym_755.symm)))
  obtain ⟨x', ε', rfl, f2, -, aux_sym_9157, -⟩ := r M c a' (f1 m') β' aux_sym_444 E' ⟨d', h_step_32550, hb'⟩ (aux_eq_lem_2933 aux_sym_9003 aux_sym_2799 ▸ u')
  have b := aux_lem_31527 (aux_decl_274 (aux_sym_7331.1 _ m₀.1)) (of_ring_hom_lem_48 (aux_decl_274 I.fr.1.1) z)
  obtain ⟨g, g2, aux_sym_8244⟩ := conj (aux_sym_8840 w _).2.1 (aux_lem_935 (aux_sym_8164 e.toAuxStruct242) hν) (aux_lem_31527 (aux_decl_274 e2) (aux_lem_28887 b)).1 fun i j => by
    rw [← mul_nonsing_inv _ (det_lem_27 b), ← sub_mul, ← one_mul ε₀, ← i₁, mul_assoc, ← mul_sub, mul_assoc]
    exact aux_sym_5200.aux_lem_5108 (fun i j => by rw [← neg_sub]; exact neg_mem (cp i j)) _ _ i j
  refine ⟨(⟨a', m'⟩, i), x', _, (aux_lem_31527 (aux_lem_28887 (aux_decl_274 f2)) (aux_lem_31527 (aux_decl_274 (aux_sym_7331.1 s (Submonoid.mem_sup_left hs.1))) (aux_decl_274 g2))).1, α, _,
    ⟨d * d', β, β', τ, h, cd.mul_left h_step_32550, mul_one β ▸ aux_lem_5129 hb (aux_lem_3587 hb'.1), one_mul β' ▸ aux_lem_5129 (aux_lem_3587 hb.1) hb', rfl, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882, aux_sym_2799⟩,
    ha, hi, E, E', u, u', ?_⟩
  rw [show ε'⁻¹ * (s * g) * (aux_sym_2809 p e.H e.μ N ν e.W * g₀) * I.e.map z = ε'⁻¹ * (s * aux_sym_2809 p e.H e.μ N ν e.W * ε₀) by
    rw [← nonsing_inv_mul_cancel_right _ ε₀ (det_lem_27 b), mul_assoc s, ← mul_assoc (aux_sym_2809 _ _ _ _ _ _), ← aux_sym_8244]; simp only [mul_assoc]]
  obtain ⟨t, rfl⟩ := aux_eq_lem_5265 ht
  obtain ⟨s, rfl⟩ := aux_eq_lem_5265 hs.1
  have cm : diagonal t * aux_sym_4323 e (diagonal s * aux_sym_2809 p e.H e.μ N ν e.W) = aux_sym_4323 e (diagonal s * aux_sym_2809 p e.H e.μ N ν e.W) * diagonal t := by
    rw [aux_sym_2809, diagonal_mul_diagonal, show aux_sym_4323 e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : aux_sym_4323 e ε'⁻¹ * aux_sym_4323 e ε' = 1 := by
    rw [← aux_sym_561, nonsing_inv_mul _ (aux_sym_1904 f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = aux_sym_4323 e _ * E
  rw [← mul_one α, ← aux_eq_lem_8832 hb, ← mul_assoc, aux_sym_2799, ← Matrix.one_mul E', ← i, aux_eq_lem_12289, aux_eq_lem_12289, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), aux_sym_9157, Matrix.mul_assoc _ (aux_sym_4323 e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, aux_sym_561 _ F, ← Matrix.mul_assoc _ _ (aux_sym_4323 e F), cm, Matrix.mul_assoc _ _ (aux_sym_4323 e F), ← aux_sym_755, aux_sym_561 ε'⁻¹, aux_sym_561 _ ε₀]
  simp only [Matrix.mul_assoc, aux_eq_lem_4216 hb, Matrix.mul_one])
end aux_sym_6671.aux_sym_6390.aux_sym_6650
