import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixMem3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix29
import Proofs.General.AuxLeLemmas201

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs6568
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 AuxNs1671.aux_sym_6599
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_9078.F (AuxNs39 aux_sym_4243 AuxNs156)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht finrankLogDef_3 complexDef_221 aux_sym_7418 aux_sym_7939 auxDef_11161 auxDef_12950 AuxNs104 aux_sym_8668 AuxNs3849 aux_sym_9820 eq_of_complex_lem_200 of_complex_lem_926 eq_of_ring_hom_complex_lem_67 aux_sym_6339 aux_sym_8026 aux_lem_16176 intermediate_field_number_field_of_complex_lem)
open AuxNs893 (aux_sym_6599 AuxNs2430 AuxNs473)
open AuxNs893.P (aux_sym_260 aux_le_lem_3008 aux_lem_26564 aux_lem_25812 aux_eq_lem_16543)
open aux_sym_3620 (E Le aux_sym_10407)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : aux_sym_2832.Sub r} {B : AuxNs6218 g} (𝒟 : aux_sym_2832.AuxNs462 g r M 𝔲) (C : B.D.AuxNs171) (C' : B.E.AuxNs171)

structure aux_decl_639 (U c c1 aux_sym_1420 : ℕ) {μ : ℕ} (α : Fin μ → ℂ) (ρ : ℂ) (V : Set (B.P r)) : Prop where
  aux_sym_7269 : aux_sym_3620.aux_sym_6058 U
  le : c1 ≤ c ∧ c ≤ U ∧ Real.log aux_sym_1420 ≤ U ∧ 0 < aux_sym_1420 ∧ (∀ i, (𝒟.α i).degree ≤ U) ∧
    Fintype.card (Fin μ ⊕ (Fin 𝒟.n × Fin (C.r M)) × (Fin 𝒟.n × Fin (C.r M))) ≤ U
  fd : ∃ K : AuxStruct297, (∀ k : AuxStruct297, ρ ∈ k → K ≤ k) ∧ (∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → ∀ t ∈ K, σ t = t) ∧ aux_sym_789 𝒟 C C' K
  ar : aux_sym_6599 (fun _ : Unit => ρ) U U
  ne : ∀ p ∈ V, p ∈ B.X r ∧ (aux_sym_2838 𝒟.θ (C.θ M)) p ≠ 0
  cf : ∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → (∀ i, σ (α i) = α i) → ∀ q q', AuxNs39 (B.X r) (aux_sym_2838 𝒟.θ (C.θ M)) σ q q' → q ∈ V → ¬ AuxNs156 (B.X r) (aux_sym_2838 𝒟.θ (C.θ M)) (aux_sym_251 M 𝔲) V q →
    q' ∈ V ∧ aux_sym_9078.F.dim (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ (C.θ M))) (aux_sym_251 M 𝔲 q') = aux_sym_9078.F.dim (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ (C.θ M))) (aux_sym_251 M 𝔲 q) ∧ ¬ AuxNs156 (B.X r) (aux_sym_2838 𝒟.θ (C.θ M)) (aux_sym_251 M 𝔲) V q'
  li : ∀ p ∈ aux_sym_2832.aux_sym_10858 g r, ∃ T ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) p, aux_sym_2832.aux_sym_7288.AuxStruct196 M 𝔲 T ∧ ∀ (k : AuxStruct297) [NumberField k], aux_sym_9820 M ∈ k → (∀ i, aux_sym_638 (𝒟.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (aux_sym_638 (aux_sym_2832.co M T) i)) ∧ (aux_sym_8668 k (aux_sym_638 (aux_sym_2832.co M T))).ncard ≤ U
  aux_sym_6549 : ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, U ≤ R' → A ≤ R' → ∀ (T T' : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y y', aux_sym_7939 M T k y → aux_sym_7939 M T' k y' →
    (aux_sym_7418 k (complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T'))) (ht y / A + A ^ c1) ∨ auxDef_11161 𝔲 (A ^ c1) T T') ∧
    (aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T')) O ∧
      (T' ∉ aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) T) ∨ AuxNs104 M 𝔲 T' O)) (ht y / A + A ^ c1) ∨ auxDef_12950 𝔲 (E 170 R') T')
  aux_sym_5138 : ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : AuxStruct297) [NumberField k] ξ, complexDef_542 C y k ξ → C.AuxStruct101 k y' → aux_sym_6671.H.aux_sym_270 B.D y (A ^ c) ∨
    aux_sym_7418 k (fun O => aux_sym_6671.H.aux_sym_9380 C y O ∨ (complexDef_221 (aux_sym_638 (C.θ 3 y)) (aux_sym_638 (C.θ 3 y')) O ∧ y' ∉ aux_sym_6671.aux_sym_1032 (B.D.aux_sym_5807 3) {y})) (ht ξ / A + A ^ c)
  aux_sym_3105 : ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : AuxStruct297) [NumberField k₀] [NumberField k], C'.AuxStruct101 k₀ y → k₀ ≤ k → C'.AuxStruct101 k y' →
    aux_sym_2733 B.E (A ^ c) y y' ∨ aux_sym_7418 k (complexDef_221 (aux_sym_638 (C'.θ 3 y)) (aux_sym_638 (C'.θ 3 y'))) (finrankLogDef_3 k₀ / A + (A + finrank ℚ k) ^ c)
  aux_sym_10231 : ∀ y (k : AuxStruct297) [NumberField k] ξ (t : ℝ), complexDef_542 C y k ξ → aux_sym_7418 k (aux_sym_6671.H.aux_sym_9380 C y) t → ht ξ ≤ c * (finrankLogDef_3 k + t + (finrank ℚ k : ℝ) ^ 2)
  aux_sym_806 : ∀ y ∈ B.D.X, ∀ (k : AuxStruct297) [NumberField k] (η : Fin (C.r M) × Fin (C.r M) → k), C.ζ 3 ∈ k → C.ζ M ∈ k →
    (∀ i, (η i : ℂ) = aux_sym_638 (C.θ M y) i) → (∃ ξ, complexDef_542 C y k ξ ∧ ht η ≤ c * (ht ξ + 1)) ∧ ∀ y' ∈ B.D.X, ∀ O : ValuationSubring ℂ,
      O.valuation (aux_sym_1420 : ℂ) = 1 → complexDef_221 (aux_sym_638 (C.θ M y)) (aux_sym_638 (C.θ M y')) O → complexDef_221 (aux_sym_638 (C.θ 3 y)) (aux_sym_638 (C.θ 3 y')) O ∧
        (¬ aux_sym_6671.H.aux_sym_9380 C y O → y' ∈ aux_sym_6671.aux_sym_1032 (B.D.aux_sym_5807 3) {y} → y' ∈ aux_sym_6671.aux_sym_1032 (B.D.aux_sym_5807 M) {y})
  aux_sym_7872 : ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (T : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ T, p ∈ V ∧ aux_sym_9078.F.dim (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ (C.θ M))) (aux_sym_251 M 𝔲 p) = k ∧ auxDef_11161 𝔲 N s.1 p.1 ∧ aux_sym_2733 B.E N (B.aux_decl_311 p) (B.aux_decl_311 s)) →
    (∀ p ∈ T, ∀ q ∈ T, aux_sym_5591 ((aux_sym_2838 𝒟.θ (C.θ M)) p) ((aux_sym_2838 𝒟.θ (C.θ M)) q) → p = q) → U * N ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < T.card →
      ∃ p ∈ T, AuxNs156 (B.X r) (aux_sym_2838 𝒟.θ (C.θ M)) (aux_sym_251 M 𝔲) V p
  hb : ∀ x ∈ V, ¬ AuxNs156 (B.X r) (aux_sym_2838 𝒟.θ (C.θ M)) (aux_sym_251 M 𝔲) V x → ∀ (k k₁ : AuxStruct297) [NumberField k] [NumberField k₁] (α' : Fin μ → k)
    (ω : Fin (C.r M) × Fin (C.r M) → k), (∀ i, (α' i : ℂ) = α i) → (∀ i, (ω i : ℂ) = aux_sym_638 (C.θ M x.2) i) → ∀ y (t : ℝ), 0 ≤ t → aux_sym_9820 M ∈ k →
      (∀ i, aux_sym_638 (𝒟.θ x.1) i ∈ k) → aux_sym_7939 M x.1 k₁ y → aux_sym_2832.aux_sym_7288.AuxStruct196 M 𝔲 x.1 → aux_sym_7418 k (AuxNs104 M 𝔲 x.1) t →
        ht y ≤ U * (finrankLogDef_3 k + t + finrank ℚ k + (ht α' + ht ω))

theorem aux_sym_5807 {U c β : ℕ} (h_step_5063 : aux_sym_3620.aux_sym_6058 U) (h1 : c ≤ U) (hβ : β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4) : β ^ 2 ≤ E 1 U ∧
    (β ^ 2) ^ c ≤ E 1 U ∧ 2 * U * β * (6 + U ^ 3 * (1 + (4 * β ^ 2 + 1) ^ c)) ≤ E 1 U ∧ 2 * c + 2 + 1 ≤ E 1 U ∧ U + 1 ≤ E 1 U := by
  subst hβ
  have h5 := le_refl U
  refine ⟨aux_sym_10407 h_step_5063 ?_, aux_sym_10407 h_step_5063 ?_, aux_sym_10407 h_step_5063 ?_, aux_sym_10407 h_step_5063 ?_, aux_sym_10407 h_step_5063 ?_⟩ <;>
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (apply Le.aux_lem_283; decide) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow

theorem aux_lem_29506 (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) {k : AuxStruct297} [NumberField k] {x y : ℂ} (a : x ∈ k) (b : y ∈ k) : aux_sym_260 (x * y) ≤ aux_sym_260 x + aux_sym_260 y := by
  have e := aux_eq_lem_16543 h0 k (⟨x, a⟩ * ⟨y, b⟩)
  rw [show aux_sym_260 (x * y) = _ from e, show aux_sym_260 x = _ from aux_eq_lem_16543 h0 k ⟨x, a⟩, show aux_sym_260 y = _ from aux_eq_lem_16543 h0 k ⟨y, b⟩, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)

theorem aux_le_lem_3006 (k : AuxStruct297) [NumberField k] : 0 ≤ finrankLogDef_3 k :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)

variable {𝒟 C C'}
set_option maxHeartbeats 800000 in
attribute [local irreducible] aux_sym_3620.E in
theorem aux_sym_216 (a : AuxStruct182) {U c c1 aux_sym_1420 μ d : ℕ} {α : Fin μ → ℂ} {ρ : ℂ} {V : Set (B.P r)} (J : aux_decl_639 𝒟 C C' U c c1 aux_sym_1420 α ρ V) {H t : ℝ} {p : B.P r}
    (hp : p ∈ V) (A1 : aux_sym_6599 α d H) (A2 : aux_sym_6599 (Sum.elim α (aux_sym_638 ((aux_sym_2838 𝒟.θ (C.θ M)) p))) d t) (aux_sym_9867 : ¬ AuxNs156 (B.X r) (aux_sym_2838 𝒟.θ (C.θ M)) (aux_sym_251 M 𝔲) V p) :
    aux_sym_6599 (Sum.elim α (aux_sym_638 ((aux_sym_2838 𝒟.θ (C.θ M)) p))) d ((d + H + 2) ^ E 1 (E 1 U)) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ i, σ (α i) = α i) ∧
      AuxNs39 (B.X r) (aux_sym_2838 𝒟.θ (C.θ M)) σ p p' ∧ (auxDef_12950 𝔲 (E 170 (E 1 U)) p'.1 ∨ aux_sym_6671.H.aux_sym_270 B.D p'.2 (E 1 U : ℕ)) := by
  classical
  obtain ⟨h_step_5063, ⟨l1, h_step_24890, h_step_731, h_step_43083, aux_sym_1596, aux_sym_4065⟩, ⟨K, aux_sym_5781, aux_sym_4889, F⟩, h_step_53863, ne, cf, li, aux_sym_6549, aux_sym_5138, aux_sym_3105, aux_sym_10231, aux_sym_806, aux_sym_7872, hb⟩ := J
  have A := aux_sym_9078.aux_sym_6397.aux_lem_11536 a.G.f.fld_1436
  have h0 := a.h0
  obtain ⟨q0, aux_sym_3922, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_5807 h_step_5063 h_step_24890 rfl
  have bQ := h_step_5063.E 1
  generalize E 1 U = Q at *
  have aux_sym_4540 : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) h_step_5063)
  obtain ⟨β, hβ, q0, aux_sym_3922, aux_sym_1323⟩ : ∃ β : ℝ, β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4 ∧ (β * 2 ^ 0) ^ 2 ≤ Q ∧ ((β * 2 ^ 0) ^ 2) ^ c ≤ Q ∧
      2 * U * β * (6 + U ^ 3 * (1 + (4 * β ^ 2 + 1) ^ c)) ≤ Q :=
    ⟨_, rfl, by rw [pow_zero, mul_one]; exact_mod_cast q0, by rw [pow_zero, mul_one]; exact_mod_cast aux_sym_3922, by exact_mod_cast aux_sym_1323⟩
  have aux_sym_7296 : 2 ≤ β := by
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ 1 + U + U ^ 3 * (1 + 4 * U) by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (n := 4)]
  have aux_sym_2105 : 2 ≤ (β * 2 ^ 0) ^ 2 := by nlinarith only [aux_sym_7296]
  have h_step_34310 := aux_sym_6549 _ aux_sym_2105 Q (by omega) q0
  have lL := Real.log_natCast_nonneg aux_sym_1420
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (4 * β ^ 2 + 1) ^ c := ⟨_, rfl⟩
  have aux_sym_5737 : 0 ≤ W := by rw [hW]; positivity
  rw [← hW] at aux_sym_1323
  refine or_iff_not_imp_right.2 fun h_step_14895 => ?_
  obtain ⟨pm, p0⟩ := ne p hp
  obtain ⟨T, aux_sym_6157, nm, hn⟩ := li p.1 pm.1
  obtain ⟨x, rfl, ex⟩ : ∃ x : B.P r, x.1 = T ∧ x.2 = p.2 := ⟨(T, p.2), rfl, rfl⟩
  have aux_sym_8863 : x ∈ B.X r := ⟨aux_sym_6157.1, ex ▸ pm.2⟩
  have aux_sym_8801 : ∀ {κ : Type} (v : κ → ℂ), aux_sym_5591 v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have aux_sym_5665 : aux_sym_5591 ((aux_sym_2838 𝒟.θ (C.θ M)) p) ((aux_sym_2838 𝒟.θ (C.θ M)) x) := aux_lem_12394 ((𝒟.sep _ pm.1 _ aux_sym_6157.1).2 (aux_sym_2832.aux_mem_lem_2483 _ aux_sym_6157)) (ex ▸ aux_sym_8801 _)
  obtain ⟨aux_sym_6776, -, aux_sym_3524⟩ := cf (RingEquiv.refl ℂ) rfl (fun _ => rfl) p x ⟨pm, aux_sym_8863, aux_sym_5665⟩ hp aux_sym_9867
  let a' : Option (Fin μ) → ℂ := fun o => o.elim ρ α
  have h_step_14608 : ∀ (σ : ℂ ≃+* ℂ) x', (∀ o, σ (a' o) = a' o) → AuxNs39 (B.X r) (aux_sym_2838 𝒟.θ (C.θ M)) σ x x' →
      ¬ auxDef_12950 𝔲 (E 170 Q) x'.1 ∧ ¬ aux_sym_6671.H.aux_sym_270 B.D x'.2 (((β * 2 ^ 0) ^ 2) ^ c) := fun σ x' s aux_sym_4629 => not_or.1 fun u =>
    h_step_14895 ⟨σ, x', fun i => s (some i), ⟨pm, aux_sym_4629.2.1, of_complex_lem_926 (fun z => p0 (funext fun i => by simpa using congrFun z i))
      (by rw [eq_of_ring_hom_complex_lem_67 aux_sym_4629, eq_of_complex_lem_200 aux_sym_5665]; ext i; simp [aux_sym_638])⟩, u.imp_right fun ⟨U, Y, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ => ⟨U, Y, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878.trans aux_sym_3922⟩⟩
  obtain ⟨aux_sym_7974, aux_sym_1793⟩ := h_step_14608 (RingEquiv.refl ℂ) x (fun _ => rfl) ⟨aux_sym_8863, aux_sym_8863, aux_sym_8801 _⟩
  clear h_step_14895
  obtain ⟨dg, -, -⟩ := aux_le_lem_3008 h0 A2
  obtain ⟨-, Ha, H0⟩ := aux_le_lem_3008 h0 A1
  obtain ⟨h_step_2312, h_step_46007, -⟩ := aux_le_lem_3008 h0 h_step_53863
  rw [← eq_of_complex_lem_200 aux_sym_5665] at dg ⊢
  have h_step_25543 : ∀ o, aux_sym_260 (a' o) ≤ H + U := by
    rintro (_ | i)
    exacts [(h_step_46007 ()).trans (le_add_of_nonneg_left H0), (Ha i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))]
  let ξ := Sum.elim a' (aux_sym_638 ((aux_sym_2838 𝒟.θ (C.θ M)) x))
  have nb : NumberField (⊥ : AuxStruct297) := NumberField.of_module_finite ℚ _
  obtain ⟨k, _, hk, aux_sym_6987⟩ : ∃ (k : AuxStruct297) (_ : NumberField k), k = ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧ finrank ℚ k ≤ U * d := by
    obtain ⟨k₀, _, d0, m0⟩ := h_step_2312.elim dg
    have h_step_55555 : ∀ i, ξ i ∈ k₀ := by
      rintro ((_ | i) | i)
      exacts [m0 (.inl ()), m0 (.inr (.inl i)), m0 (.inr (.inr i))]
    exact ⟨_, intermediate_field_number_field_of_complex_lem ⊥ fun i => aux_sym_9078.aux_sym_6397.of_complex_lem_325 k₀ (h_step_55555 i), rfl, (IntermediateField.finrank_le_of_le_right (sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_step_55555)))).trans d0⟩
  have aux_sym_4763 : ∀ (O : ValuationSubring ℂ) σ, O.valuation ((1 : ℕ) : ℂ) = 1 → AuxNs3849 O σ → ∀ a ∈ (⊥ : AuxStruct297), σ a = a :=
    fun O σ _ _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      simp
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ aux_lem_16176 ⊥ ξ i
  replace aux_sym_5781 := aux_sym_5781 k (mk (.inl none))
  obtain ⟨m1, aux_sym_1112⟩ := F.aux_sym_208 a aux_sym_8863 aux_sym_5781 fun i => mk (.inr i)
  obtain ⟨h_step_51675, aux_sym_5835⟩ := hn k (aux_sym_5781 F.z) m1
  replace h_step_51675 : ∀ i, IsAlgebraic ℚ (aux_sym_4369 𝒟 C C' x i) := Sum.rec h_step_51675 fun i =>
    IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, aux_sym_1112 i⟩ : k))
  obtain ⟨k₁, _, h_step_55162, h_step_18492, aux_sym_5835, h_step_5384⟩ : ∃ (k₁ : AuxStruct297) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, aux_sym_4369 𝒟 C C' x i ∈ k₁) ∧
      (aux_sym_8668 k (aux_sym_4369 𝒟 C C' x)).ncard ≤ U ∧ finrank ℚ k₁ ≤ U * finrank ℚ k := by
    have := intermediate_field_number_field_of_complex_lem k h_step_51675
    have u : (aux_sym_8668 k (aux_sym_4369 𝒟 C C' x)).ncard ≤ U := (Set.ncard_le_ncard_of_injOn (· ∘ Sum.inl)
      (by rintro _ ⟨σ, s, rfl⟩; exact ⟨σ, s, rfl⟩) (by
        rintro _ ⟨σ, s, rfl⟩ _ ⟨σ', s', rfl⟩ e
        exact funext (Sum.rec (congrFun e) fun i => (s _ (aux_sym_1112 i)).trans (s' _ (aux_sym_1112 i)).symm))
      (aux_sym_2832.aux_sym_7288.finrank_le_of_number_field_complex_lem k _ fun i => aux_lem_16176 k (aux_sym_4369 𝒟 C C' x) (Sum.inl i)).1).trans aux_sym_5835
    exact ⟨_, this, le_sup_left, aux_lem_16176 k _, u, aux_sym_2832.aux_sym_7288.aux_lem_17749 A k h_step_51675 u⟩
  obtain ⟨y, aux_sym_8060⟩ : ∃ y, aux_sym_7939 M x.1 k₁ y := ⟨_, (F.aux_sym_8060 aux_sym_8863 (aux_sym_5781.trans h_step_55162) h_step_18492).1⟩
  obtain ⟨ω, hω⟩ : ∃ ω : _ → k, ∀ i, (ω i : ℂ) = aux_sym_638 (C.θ M x.2) i := ⟨fun i => ⟨_, aux_sym_1112 (.inr (.inl i))⟩, fun _ => rfl⟩
  obtain ⟨⟨z, aux_sym_874, aux_sym_755⟩, lv⟩ := aux_sym_806 _ aux_sym_8863.2 k ω (aux_sym_5781 F.aux_sym_2634) (aux_sym_5781 F.aux_sym_10683) hω
  obtain ⟨h_step_48474, h_step_24269⟩ := aux_sym_2832.aux_sym_7288.finrank_le_of_number_field_complex_lem ⊥ k mk
  obtain ⟨𝒮, h_step_2388, cS⟩ : ∃ 𝒮 : Finset _, ↑𝒮 = aux_sym_8668 ⊥ ξ \ {ξ} ∧ 𝒮.card ≤ finrank ℚ k := ⟨h_step_48474.diff.toFinset, Set.Finite.coe_toFinset _, by
    rw [← Set.ncard_eq_toFinset_card _ h_step_48474.diff]; exact (Set.ncard_le_ncard Set.diff_subset h_step_48474).trans h_step_24269⟩
  have h_step_52365 : 1 ≤ finrank ℚ k := Module.finrank_pos
  obtain ⟨I, aux_sym_8671, aux_sym_10340⟩ : ∃ I : ℕ, (finrank ℚ k : ℝ) ≤ 2 ^ I ∧ (2 : ℝ) ^ I ≤ 2 * finrank ℚ k := ⟨Nat.log 2 (finrank ℚ k) + 1,
    by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le,
    by rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  obtain ⟨j, hj, sj⟩ := aux_sym_2832.aux_sym_7288.aux_sym_5878 𝒮 (fun i aux_sym_444 => ∃ x', (∃ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) ∧ AuxNs39 (B.X r) (aux_sym_2838 𝒟.θ (C.θ M)) σ x x') ∧
      Sum.elim a' (aux_sym_638 ((aux_sym_2838 𝒟.θ (C.θ M)) x')) = aux_sym_444 ∧
      auxDef_11161 𝔲 (((β * 2 ^ i) ^ 2) ^ c) x.1 x'.1 ∧ aux_sym_2733 B.E (((β * 2 ^ i) ^ 2) ^ c) (B.aux_decl_311 x') (B.aux_decl_311 x)) |(U : ℝ)| β I (by linarith)
    (abs_nonneg _) (fun i s _ hS => by
      have aux_sym_5471 : 2 ≤ β * 2 ^ i := aux_sym_7296.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
      rw [← Finset.card_image_of_injOn (f := fun x => x ∘ Sum.inr) fun u hu u' hu' e => by
        obtain ⟨_, -, rfl, -⟩ := hS u hu
        obtain ⟨_, -, rfl, -⟩ := hS u' hu'
        exact congrArg _ e]
      refine aux_sym_3750 aux_sym_5471 (fun f => aux_sym_7872 x aux_sym_8863 (aux_sym_9078.F.dim (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ (C.θ M))) (aux_sym_251 M 𝔲 x)) _ f
        (one_le_pow₀ (one_le_pow₀ (one_le_two.trans aux_sym_5471)))) _ (Finset.forall_mem_image.2 fun t ht => ?_)
      obtain ⟨x', ⟨σ, hσ, aux_sym_4629⟩, rfl, nb⟩ := hS t ht
      obtain ⟨v1, v2, v3⟩ := cf σ (hσ none) (fun i => hσ (some i)) x x' aux_sym_4629 aux_sym_6776 aux_sym_3524
      exact ⟨x', ⟨v1, v2, nb⟩, v3, rfl⟩)
    ((Nat.cast_le.2 cS).trans (aux_sym_8671.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  rw [Nat.abs_cast] at sj
  have aux_sym_3129 := aux_sym_6339 y
  have z0 := aux_sym_6339 z
  have aux_sym_8942 := aux_le_lem_3006 k
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (finrank ℚ k : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have aux_sym_3415 : 0 ≤ Y := by rw [hY]; positivity
  have le : ∀ i ≤ I, ∀ c' ≤ c, ∀ u s : ℝ, u ≤ ht y + ht z + finrankLogDef_3 k → 0 ≤ s → s ≤ finrank ℚ k ^ 2 → u / (β * 2 ^ i) ^ 2 +
      ((β * 2 ^ i) ^ 2 + s) ^ c' ≤ (ht y + ht z + finrankLogDef_3 k) * (1 / (β * 2 ^ i) ^ 2) + Y := fun i u c' v w s aux_sym_3055 aux_sym_2416 aux_sym_9490 => by
    rw [mul_one_div, hY, hW]
    exact add_le_add (div_le_div_of_nonneg_right aux_sym_3055 (sq_nonneg _)) ((aux_sym_43 aux_sym_7296 aux_sym_10340 u v).2.2.2 s aux_sym_2416 aux_sym_9490)
  have aux_sym_7842 := fun i u c' v w aux_sym_3055 => le i u c' v w 0 aux_sym_3055 le_rfl (sq_nonneg _)
  simp only [add_zero] at aux_sym_7842
  obtain ⟨aux_sym_9989, hl⟩ : ∃ aux_sym_9989, aux_sym_9989 = 3 * (H + U) + 1 := ⟨_, rfl⟩
  have e1 := aux_sym_2832.aux_sym_7288.AuxNs444.finrank_log_le_of_intermediate_field_lem_3 a.G.f.fld_1436 ⊥ 1 one_pos aux_sym_4763 _ ξ k 𝒮
    (fun t => aux_sym_9989 + U ^ 3 * ((ht y + ht z + finrankLogDef_3 k) * (1 / (β * 2 ^ j t) ^ 2) + (Real.log aux_sym_1420 + Y))) hk h_step_2388 fun aux_sym_444 h' k' _ aux_sym_2730 h_step_38658 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := h_step_2388.le h'
      obtain ⟨aux_sym_7167, aux_sym_4350⟩ := hj fun i => σ₀ (ξ i)
      show aux_sym_7418 k' _ (aux_sym_9989 + U ^ 3 * ((ht y + ht z + finrankLogDef_3 k) * (1 / (β * 2 ^ j fun i => σ₀ (ξ i)) ^ 2) + (Real.log aux_sym_1420 + Y)))
      generalize j _ = i at aux_sym_7167 aux_sym_4350 ⊢
      by_cases fx : ∀ o, σ₀ (a' o) = a' o
      swap
      · obtain ⟨o, ho⟩ := not_forall.1 fx
        exact (aux_sym_2832.aux_sym_7288.eq_of_number_field_ring_hom_lem_10 a.wt h0 k' (aux_sym_2730 (mk (.inl o))) (h_step_38658 (.inl o)) ho (h_step_25543 o)).mono
          (fun O ⟨σ, s1, s2⟩ => ⟨σ, s1, congrFun s2 (.inl o)⟩) (hl ▸ le_add_of_nonneg_right (by positivity))
      refine (aux_sym_2832.aux_sym_7288.log_of_intermediate_field_number_field_lem A a.wt ⊥ k k' hk one_pos aux_sym_4763 h_step_51675 aux_sym_5835 s0 aux_sym_2730 h_step_38658
        (t := (ht y + ht z + finrankLogDef_3 k) * (1 / (β * 2 ^ i) ^ 2) + (Real.log aux_sym_1420 + Y)) (by positivity) fun σ aux_sym_7098 s2 k₃ _ h_step_8740 aux_sym_9946 aux_sym_3185 => ?_).mono
        (fun _ u => u) (add_le_add (by rw [Nat.cast_one, Real.log_one, hl]; positivity) le_rfl)
      have aux_sym_9858 : ∀ o, σ (a' o) = a' o := fun o => (s2 (.inl o)).trans (fx o)
      have s1 := aux_sym_4889 σ (aux_sym_9858 none)
      obtain ⟨x', aux_sym_4629, e⟩ := F.aux_sym_4629 a s1 aux_sym_8863
      have e' : Sum.elim a' (aux_sym_638 ((aux_sym_2838 𝒟.θ (C.θ M)) x')) = fun i => σ₀ (ξ i) :=
        funext (Sum.rec (fun o => (fx o).symm) fun i => (congrFun (eq_of_ring_hom_complex_lem_67 aux_sym_4629) i).trans (s2 (.inr i)))
      obtain ⟨p1, r1⟩ := F.aux_sym_8060 aux_sym_8863 (aux_sym_5781.trans h_step_8740) aux_sym_9946
      obtain ⟨p2, r2⟩ := F.aux_sym_8060 aux_sym_4629.2.1 (aux_sym_5781.trans h_step_8740) (e ▸ aux_sym_3185)
      have hy := (aux_sym_8026 h0 fun i => (p1.2.2 i).trans (aux_sym_8060.2.2 i).symm).trans_le (show ht y ≤ ht y + ht z + finrankLogDef_3 k by linarith only [z0, aux_sym_8942])
      have hz := (aux_sym_8026 h0 fun i => (r1.2 i).trans (aux_sym_874.2 i).symm).trans_le (show ht z ≤ ht y + ht z + finrankLogDef_3 k by linarith only [aux_sym_3129, aux_sym_8942])
      have A2 := (aux_sym_43 aux_sym_7296 aux_sym_10340 aux_sym_7167 l1).2.1.trans' aux_sym_7296
      rw [← e]
      rcases aux_sym_4350 with rfl | aux_sym_8639
      · by_cases o : x'.1 ∈ aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) x.1)
        · refine aux_sym_2832.aux_sym_7288.aux_sym_7418.mono (aux_lem_30394 a.wt h_step_43083 ((aux_sym_5138 _ aux_sym_2105 _ _ k₃ _ r1 r2.1).resolve_left aux_sym_1793) ?_) (fun _ u => u) ?_
          · exact fun O v m => or_iff_not_imp_left.2 fun nb => ⟨of_complex_lem_447 m (.inr ∘ .inr ∘ .inr ∘ .inl), fun u =>
              F.aux_sym_3399 aux_sym_8863 aux_sym_4629.2.1 (fun w => ne (e'.symm.trans (congrArg (Sum.elim a') w))) o
                ((lv _ aux_sym_4629.2.1.2 O v (of_complex_lem_447 m (.inr ∘ .inr ∘ .inl))).2 nb u)⟩
          linarith only [aux_sym_7842 0 aux_sym_7167 _ le_rfl _ hz]
        · exact ((h_step_34310 _ _ k₃ _ _ p1 p2).2.resolve_right (h_step_14608 _ _ aux_sym_9858 aux_sym_4629).1).mono (fun O m => ⟨of_complex_lem_447 m .inl, .inl o⟩)
            (by linarith only [lL, aux_sym_7842 0 aux_sym_7167 _ l1 _ hy])
      rcases (aux_sym_6549 _ A2 (U + ⌈(β * 2 ^ i) ^ 2⌉₊) (Nat.le_add_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_left _ _)))
        _ _ k₃ _ _ p1 p2).1 with w | ⟨𝔮, N₁, aux_sym_3055, w⟩
      · exact w.mono (fun O m => of_complex_lem_447 m .inl) (by linarith only [lL, aux_sym_7842 i aux_sym_7167 _ l1 _ hy])
      obtain ⟨k₀, _, _, f1, f2, aux_sym_2616, aux_sym_9157⟩ := number_field_finrank_le_of_intermediate_field_lem_2 σ hk (k₃ := k₃) (fun t u => (aux_sym_7098 t u).symm ▸ bot_le (a := k₃) u)
        (Sum.rec (fun o => Set.mem_of_eq_of_mem (aux_sym_9858 o) (h_step_8740 (mk (.inl o)))) fun i => aux_sym_3185 (.inr (.inl i)))
      rcases aux_sym_3105 _ A2 _ _ k₀ (k ⊔ k₀) ⟨aux_sym_1943 aux_sym_4629.2.1, inferInstance, s1 _ F.h_step_6189 ▸ aux_sym_2616 _ (aux_sym_5781 F.h_step_6189), fun s t => Set.mem_of_eq_of_mem
        (congrFun (F.aux_sym_9789 s1 aux_sym_4629) (s, t)) (aux_sym_2616 _ (aux_sym_1112 (.inr (.inr (.inr (s, t))))))⟩ le_sup_right ⟨aux_sym_1943 aux_sym_8863, inferInstance,
          le_sup_left (a := k) (aux_sym_5781 F.h_step_6189), fun s t => le_sup_left (a := k) (aux_sym_1112 (.inr (.inr (.inr (s, t)))))⟩ with v | v
      · exact (aux_sym_8639 ⟨x', ⟨σ, aux_sym_9858, aux_sym_4629⟩, e', ⟨𝔮, N₁, aux_sym_3055.trans (aux_sym_43 aux_sym_7296 aux_sym_10340 aux_sym_7167 l1).2.2.1, w⟩, v⟩).elim
      · exact (((a.wt _).2.2.2 k₃ _ _ 1 (sup_le h_step_8740 aux_sym_9157)).1 v).mono (fun O m => of_complex_lem_36 (of_complex_lem_447 m (.inr ∘ .inr ∘ .inr ∘ .inr)))
          (by linarith only [lL, le i aux_sym_7167 _ le_rfl (finrankLogDef_3 k₀) _ (by linarith only [f1, aux_sym_3129, z0]) (Nat.cast_nonneg _) f2])
  have aux_sym_4613 : ∀ c' ≤ c, ∀ u ≤ ht y + ht z + finrankLogDef_3 k, u / (β * 2 ^ 0) ^ 2 + ((β * 2 ^ 0) ^ 2) ^ c' ≤ (ht y + ht z + finrankLogDef_3 k) / β + Y :=
    fun c' v u w => (aux_sym_7842 0 (Nat.zero_le _) c' v u w).trans (add_le_add (by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (two_pos.trans_le aux_sym_7296) (aux_sym_43 aux_sym_7296 aux_sym_10340 (Nat.zero_le _) v).2.1) le_rfl)
  have h_step_31829 := two_pos.trans_le aux_sym_7296
  have e2 := (aux_sym_10231 _ k z _ aux_sym_874 (((aux_sym_5138 _ aux_sym_2105 _ _ k z aux_sym_874 aux_sym_874.1).resolve_left aux_sym_1793).mono (fun _ => .inl)
    (aux_sym_4613 _ le_rfl _ (by linarith only [aux_sym_3129, aux_sym_8942])))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_step_24890) (by positivity))
  have aux_sym_7858 := hb x aux_sym_6776 aux_sym_3524 k k₁ (fun i => ⟨α i, mk (.inl (some i))⟩) ω (fun _ => rfl) hω y (U * ((ht y + ht z + finrankLogDef_3 k) / β + Y)) (by positivity) (aux_sym_5781 F.z) m1 aux_sym_8060 nm
    (((a.wt k).2.2.2 k₁ _ _ U h_step_55162).2 h_step_5384 (((h_step_34310 _ _ k₁ y y aux_sym_8060 aux_sym_8060).2.resolve_right aux_sym_7974).mono
      (fun O u => ⟨⟨RingEquiv.refl ℂ, fun t _ _ => by simp, rfl⟩, .inr u⟩) (aux_sym_4613 _ l1 _ (by linarith only [z0, aux_sym_8942]))))
  have ha : ht (k := k) (fun i => ⟨α i, mk (.inl (some i))⟩) ≤ H := by
    obtain ⟨_, _, _, -, b, c⟩ := A1
    exact (aux_sym_8026 h0 fun i => (b i).symm).trans_le c
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add (𝒮.card : ℝ)] at e1
  rw [hl] at e1
  have d0 := Nat.cast_nonneg (α := ℝ) d
  have h_step_47226 : (U : ℝ) + 1 ≤ Q := by exact_mod_cast aux_sym_4257
  obtain ⟨aux_sym_6595, aux_sym_8197⟩ := aux_sym_373 (X := d + H + 2) aux_sym_3129 z0 aux_sym_8942 aux_sym_4540 aux_sym_5737 H0 (Nat.cast_nonneg _) (Nat.cast_le.2 cS) (Nat.one_le_cast.2 h_step_52365)
    (le_trans (by exact_mod_cast aux_sym_6987) (mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ _ by linarith only [H0]) (Nat.cast_nonneg U)))
    (by linarith only [d0]) h_step_731 (by
      rw [Nat.cast_one, Real.log_one, add_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      exact mul_le_of_le_one_right zero_le_two (Real.log_two_lt_d9.le.trans (by norm_num))) ha hY hβ sj aux_sym_1323 aux_sym_1492 h_step_47226 e1 e2
    (aux_sym_755.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_step_24890) (by positivity))) aux_sym_7858
  have aux_sym_5471 : (2 : ℝ) ≤ d + H + 2 := by linarith only [d0, H0]
  have aux_sym_7695 : H ≤ d + H + 2 := by linarith only [d0]
  generalize d + H + 2 = X at aux_sym_5471 aux_sym_7695 aux_sym_6595 aux_sym_8197 ⊢
  have aux_sym_4884 : (1 : ℝ) ≤ Q := by linarith only [h_step_47226, aux_sym_4540]
  have h_step_41888 : X ≤ (Q * X) ^ Q := (le_mul_of_one_le_left (by linarith only [aux_sym_5471]) aux_sym_4884).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le aux_sym_4884 (by linarith only [aux_sym_5471])) (by omega))
  obtain ⟨_, cc, -, n0, -⟩ := nm
  obtain ⟨n1, aux_sym_6544⟩ := aux_sym_2832.aux_sym_7288.of_complex_lem_795 h0 𝒟.α (x := aux_sym_9078.F.aux_sym_138 (aux_sym_2832.co M) (none, cc none) x.1) ⟨k₁, inferInstance, le_rfl, fun i => h_step_18492 (.inl (i, _))⟩
    (fun i => ((aux_le_lem_3008 h0 ⟨k₁, inferInstance, y, le_rfl, aux_sym_8060.2.2, aux_sym_6595⟩).2.1 (i, _) :)) (aux_sym_3129.trans aux_sym_6595) aux_sym_1596
  have aux_sym_1186 := aux_lem_25812 h0 n1 aux_sym_6544
  rw [aux_sym_2832.aux_sym_7288.eq_of_complex_lem_888 𝒟 (AuxNs893.P.aux_lem_28525 n0)] at aux_sym_1186
  have aux_sym_9071 := (aux_le_lem_3008 h0 ⟨k, inferInstance, ω, le_rfl, hω, aux_sym_8197⟩).2.1
  have aux_sym_8455 := aux_sym_3129.trans aux_sym_6595
  have aux_sym_9878 := mul_le_mul_of_nonneg_right h_step_47226 aux_sym_8455
  have aux_sym_6223 := le_mul_of_one_le_left aux_sym_8455 aux_sym_4884
  obtain ⟨k₂, n₂, w, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_lem_26564 h0 dg (t := 2 * (Q * (Q * X) ^ Q)) (U := Q) (by
    rintro (i | i)
    · exact (Ha i).trans (by linarith only [aux_sym_7695, h_step_41888, aux_sym_6223, aux_sym_8455])
    · exact (congrArg aux_sym_260 (mul_div_mul_comm _ _ _ _)).trans_le ((aux_lem_29506 h0 (m1 (i.1.1, i.2.1)) (aux_sym_1112 (.inr (.inl (i.1.2, i.2.2))))).trans
        ((add_le_add (aux_sym_1186 _) (aux_sym_9071 (i.1.2, i.2.2))).trans (by linarith only [aux_sym_9878, aux_sym_8455])))) (by positivity) (by omega)
  exact ⟨k₂, n₂, w, aux_sym_8407, aux_sym_6691, aux_sym_5404.trans (AuxNs893.P.aux_sym_373 bQ aux_sym_5471 (by linarith only [aux_sym_4884]))⟩
end AuxNs5875.AuxNs6568
