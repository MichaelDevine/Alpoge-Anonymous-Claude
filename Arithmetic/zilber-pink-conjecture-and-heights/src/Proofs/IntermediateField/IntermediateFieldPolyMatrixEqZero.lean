import Mathlib
import Proofs.Derivation.DerivationMatrixDet49

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs64
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157

section aux_sym_3532
variable (T : aux_sym_6157)

theorem aux_eq_zero_lem_1980 (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn aux_sym_4014 id ({f} : Set T.R) := (linearIndepOn_singleton_iff aux_sym_4014).2 hf
  have h2 := T.ind {f} h1
  have h3 := (linearIndepOn_singleton_iff ℂ).1 h2
  apply h3
  funext x
  exact h x

theorem eq_zero_of_finset_sum_lem_11 (g : ℕ → T.R) (L : ℕ) (hg : ∀ j, T.aux_sym_235 j (g j))
    (hs : ∑ j ∈ Finset.range L, g j = 0) (j : ℕ) (hj : j < L) : g j = 0 := by
  apply aux_eq_zero_lem_1980
  intro x
  let P : Polynomial ℂ := ∑ i ∈ Finset.range L, Polynomial.C (T.ev x (g i)) * Polynomial.X ^ i
  have aux_sym_5102 : ∀ s : ℂ, s ≠ 0 → P.eval s = 0 := by
    intro s hs0
    have e : ∀ i, T.ev (Units.mk0 s hs0 • x) (g i) = s ^ i * T.ev x (g i) := fun i => hg i _ x
    have h0 : T.ev (Units.mk0 s hs0 • x) (∑ i ∈ Finset.range L, g i) = 0 := by rw [hs, map_zero]
    rw [map_sum] at h0
    simp only [e] at h0
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h0]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro s hs
    exact aux_sym_5102 s hs
  have hc := congrArg (fun q => Polynomial.coeff q j) hP
  simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  simpa [Finset.sum_ite_eq, hj] using hc

theorem aux_lem_31994 (j : ℕ) : T.aux_sym_235 j 0 := fun s x => by simp

theorem aux_lem_20162 {j : ℕ} {f g : T.R} (hf : T.aux_sym_235 j f) (hg : T.aux_sym_235 j g) : T.aux_sym_235 j (f + g) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    have h2 : T.ev (s • x) g = s.1 ^ j * T.ev x g := hg s x
    show T.ev (s • x) (f + g) = s.1 ^ j * T.ev x (f + g)
    rw [map_add, map_add, h1, h2]; ring

theorem aux_lem_33056 {j : ℕ} {f : T.R} (hf : T.aux_sym_235 j f) : T.aux_sym_235 j (-f) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    show T.ev (s • x) (-f) = s.1 ^ j * T.ev x (-f)
    rw [map_neg, map_neg, h1]; ring

theorem aux_lem_8018 {j : ℕ} {f g : T.R} (hf : T.aux_sym_235 j f) (hg : T.aux_sym_235 j g) : T.aux_sym_235 j (f - g) := by
  rw [sub_eq_add_neg]; exact aux_lem_20162 T hf (aux_lem_33056 T hg)

theorem aux_lem_7986 {j l : ℕ} {f g : T.R} (hf : T.aux_sym_235 j f) (hg : T.aux_sym_235 l g) : T.aux_sym_235 (j + l) (f * g) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    have h2 : T.ev (s • x) g = s.1 ^ l * T.ev x g := hg s x
    show T.ev (s • x) (f * g) = s.1 ^ (j + l) * T.ev x (f * g)
    rw [map_mul, map_mul, h1, h2]; ring

theorem aux_lem_24031 : T.aux_sym_235 0 1 := fun s x => by simp

theorem alg_hom_lem_34 (b : aux_sym_4014) : T.aux_sym_235 0 (algebraMap aux_sym_4014 T.R b) := fun s x => by simp

noncomputable def auxDef_1898 (f : T.R) : ℕ := Classical.choose (T.aux_sym_8744 f)
noncomputable def auxDef_3276 (f : T.R) : ℕ → T.R := Classical.choose (Classical.choose_spec (T.aux_sym_8744 f))
noncomputable def auxDef_9508 (j : ℕ) (f : T.R) : T.R := if j < auxDef_1898 T f then auxDef_3276 T f j else 0

theorem aux_lem_32037 (f : T.R) (j : ℕ) : T.aux_sym_235 j (auxDef_3276 T f j) :=
  (Classical.choose_spec (Classical.choose_spec (T.aux_sym_8744 f))).1 j

theorem finset_sum_eq_lem_114 (f : T.R) : f = ∑ j ∈ Finset.range (auxDef_1898 T f), auxDef_3276 T f j :=
  (Classical.choose_spec (Classical.choose_spec (T.aux_sym_8744 f))).2

theorem aux_lem_33106 (j : ℕ) (f : T.R) : T.aux_sym_235 j (auxDef_9508 T j f) := by
  unfold auxDef_9508; split_ifs
  · exact aux_lem_32037 T f j
  · exact aux_lem_31994 T j

theorem aux_eq_zero_lem_752 (j : ℕ) (f : T.R) (h : auxDef_1898 T f ≤ j) : auxDef_9508 T j f = 0 := by
  unfold auxDef_9508; rw [if_neg (by omega)]

theorem finset_sum_eq_lem_63 (u : ℕ → T.R) (n L : ℕ) (aux_sym_6924 : n ≤ L) (hu : ∀ j, n ≤ j → u j = 0) :
    ∑ j ∈ Finset.range L, u j = ∑ j ∈ Finset.range n, u j := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 aux_sym_6924)
  intro j _ hj
  exact hu j (by simpa using hj)

theorem finset_sum_eq_lem_38 (f : T.R) : f = ∑ j ∈ Finset.range (auxDef_1898 T f), auxDef_9508 T j f := by
  conv_lhs => rw [finset_sum_eq_lem_114 T f]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  unfold auxDef_9508; rw [if_pos (Finset.mem_range.1 hj)]

theorem eq_of_finset_sum_lem_4 (f : T.R) (h : ℕ → T.R) (M : ℕ) (hh : ∀ j, T.aux_sym_235 j (h j))
    (hM : ∀ j, M ≤ j → h j = 0) (hf : f = ∑ j ∈ Finset.range M, h j) (j : ℕ) :
    auxDef_9508 T j f = h j := by
  by_cases hj : j < auxDef_1898 T f + M
  · have hs : ∑ i ∈ Finset.range (auxDef_1898 T f + M), (auxDef_9508 T i f - h i) = 0 := by
      rw [Finset.sum_sub_distrib,
        finset_sum_eq_lem_63 T _ (auxDef_1898 T f) _ (by omega) (fun i hi => aux_eq_zero_lem_752 T i f hi),
        finset_sum_eq_lem_63 T _ M _ (by omega) hM, ← finset_sum_eq_lem_38 T f, ← hf, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_finset_sum_lem_11 T (fun i => auxDef_9508 T i f - h i) _
      (fun i => aux_lem_8018 T (aux_lem_33106 T i f) (hh i)) hs j hj)
  · rw [aux_eq_zero_lem_752 T j f (by omega), hM j (by omega)]

theorem aux_eq_lem_11269 (d : ℕ) (e : T.R) (he : T.aux_sym_235 d e) (j : ℕ) :
    auxDef_9508 T j e = if j = d then e else 0 := by
  refine eq_of_finset_sum_lem_4 T e (fun j => if j = d then e else 0) (d + 1) (fun j => ?_) (fun j hj => ?_) ?_ j
  · split_ifs with h
    · subst h; exact he
    · exact aux_lem_31994 T j
  · rw [if_neg (by omega)]
  · rw [Finset.sum_ite_eq' (Finset.range (d + 1)) d, if_pos (Finset.mem_range.2 (by omega))]

theorem aux_sym_1893 (j : ℕ) : auxDef_9508 T j 0 = 0 := by
  rw [aux_eq_lem_11269 T 0 0 (aux_lem_31994 T 0) j]; split_ifs <;> rfl

theorem aux_sym_2020 (f g : T.R) (j : ℕ) : auxDef_9508 T j (f + g) = auxDef_9508 T j f + auxDef_9508 T j g := by
  refine eq_of_finset_sum_lem_4 T (f + g) (fun j => auxDef_9508 T j f + auxDef_9508 T j g) (auxDef_1898 T f + auxDef_1898 T g)
    (fun j => aux_lem_20162 T (aux_lem_33106 T j f) (aux_lem_33106 T j g)) (fun j hj => ?_) ?_ j
  · rw [aux_eq_zero_lem_752 T j f (by omega), aux_eq_zero_lem_752 T j g (by omega), add_zero]
  · rw [Finset.sum_add_distrib,
      finset_sum_eq_lem_63 T _ (auxDef_1898 T f) _ (by omega) (fun i hi => aux_eq_zero_lem_752 T i f hi),
      finset_sum_eq_lem_63 T _ (auxDef_1898 T g) _ (by omega) (fun i hi => aux_eq_zero_lem_752 T i g hi),
      ← finset_sum_eq_lem_38 T f, ← finset_sum_eq_lem_38 T g]

theorem aux_sym_1625 (f : T.R) (j : ℕ) : auxDef_9508 T j (-f) = -auxDef_9508 T j f := by
  have h := aux_sym_2020 T f (-f) j
  rw [add_neg_cancel, aux_sym_1893] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem aux_eq_lem_5635 (f g : T.R) (j : ℕ) : auxDef_9508 T j (f - g) = auxDef_9508 T j f - auxDef_9508 T j g := by
  rw [sub_eq_add_neg, aux_sym_2020, aux_sym_1625, ← sub_eq_add_neg]

theorem aux_le_lem_9321 (d : ℕ) (e : T.R) (he : T.aux_sym_235 d e) (f : T.R) (j : ℕ) :
    auxDef_9508 T j (e * f) = if d ≤ j then e * auxDef_9508 T (j - d) f else 0 := by
  refine eq_of_finset_sum_lem_4 T (e * f) (fun j => if d ≤ j then e * auxDef_9508 T (j - d) f else 0)
    (d + auxDef_1898 T f) (fun j => ?_) (fun j hj => ?_) ?_ j
  · split_ifs with h
    · have := aux_lem_7986 T he (aux_lem_33106 T (j - d) f)
      rwa [Nat.add_sub_cancel' h] at this
    · exact aux_lem_31994 T j
  · split_ifs with h
    · rw [aux_eq_zero_lem_752 T (j - d) f (by omega), mul_zero]
    · rfl
  · rw [Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range d, (if d ≤ x then e * auxDef_9508 T (x - d) f else 0) = 0 :=
      Finset.sum_eq_zero (fun x hx => if_neg (by simp at hx; omega))
    have h2 : ∀ x, (if d ≤ d + x then e * auxDef_9508 T (d + x - d) f else 0) = e * auxDef_9508 T x f :=
      fun x => by rw [if_pos (by omega), Nat.add_sub_cancel_left]
    rw [h1, zero_add, Finset.sum_congr rfl (fun x _ => h2 x), ← Finset.mul_sum, ← finset_sum_eq_lem_38 T f]

theorem subring_mem_lem_11 (G : Set T.R) (hG : ∀ g ∈ G, ∃ d, T.aux_sym_235 d g) (f : T.R)
    (hf : f ∈ Subring.closure G) (j : ℕ) : auxDef_9508 T j f ∈ Subring.closure G := by
  rw [Subring.mem_closure_iff] at hf
  revert j
  induction hf using AddSubgroup.closure_induction with
  | mem y hy =>
    induction hy using Submonoid.closure_induction_left with
    | one =>
      intro j
      rw [aux_eq_lem_11269 T 0 1 (aux_lem_24031 T) j]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    | mul_left g hg y hy ih =>
      intro j
      obtain ⟨d, hd⟩ := hG g hg
      rw [aux_le_lem_9321 T d g hd y j]
      split_ifs
      · exact mul_mem (Subring.subset_closure hg) (ih (j - d))
      · exact zero_mem _
  | zero => intro j; rw [aux_sym_1893]; exact zero_mem _
  | add x y hx hy ihx ihy => intro j; rw [aux_sym_2020]; exact add_mem (ihx j) (ihy j)
  | neg x hx ih => intro j; rw [aux_sym_1625]; exact neg_mem (ih j)

end aux_sym_3532

section aux_sym_8097
variable {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ)

theorem aux_mem_lem_2496 (a : m.A V ⊤) (j : ℕ) : auxDef_9508 T j a.1 ∈ m.A V ⊤ := by
  refine subring_mem_lem_11 T ((T.aux_sym_2745 V ⊤ : Set T.R) ∪ Set.range m.z) ?_ a.1 a.2 j
  rintro g (hg | ⟨i, rfl⟩)
  · obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hg
    exact ⟨0, alg_hom_lem_34 T b⟩
  · exact ⟨1, m.aux_sym_7014 i⟩

theorem aux_eq_lem_4268 (w : m.A V ⊤) (hw : w ∈ m.aux_sym_251 V ⊤) (j : ℕ) :
    ∃ u ∈ m.aux_sym_251 V ⊤, u.1 = auxDef_9508 T j w.1 := by
  suffices H : ∀ c : m.A V ⊤, ∀ j, ∃ u ∈ m.aux_sym_251 V ⊤, u.1 = auxDef_9508 T j (c.1 * w.1) by
    simpa using H 1 j
  have hw' : w ∈ Submodule.span (m.A V ⊤)
      {a : m.A V ⊤ | ∃ b : aux_sym_4014, V.valuation (b : ℂ) < 1 ∧ a.1 = algebraMap aux_sym_4014 T.R b} := hw
  clear hw
  induction hw' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    intro c j
    have hx' : x ∈ m.aux_sym_251 V ⊤ := Ideal.subset_span ⟨b, hb, hxb⟩
    refine ⟨⟨auxDef_9508 T j c.1, aux_mem_lem_2496 m V c j⟩ * x, Ideal.mul_mem_left _ _ hx', ?_⟩
    rw [mul_comm c.1 x.1, hxb, aux_le_lem_9321 T 0 _ (alg_hom_lem_34 T b), if_pos (Nat.zero_le _),
      Nat.sub_zero, ← hxb, mul_comm]
    rfl
  | zero => intro c j; exact ⟨0, zero_mem _, by simp [aux_sym_1893]⟩
  | add x y hx hy ihx ihy =>
    intro c j
    obtain ⟨u₁, h₁, e₁⟩ := ihx c j
    obtain ⟨aux_sym_2424, h₂, e₂⟩ := ihy c j
    exact ⟨u₁ + aux_sym_2424, add_mem h₁ h₂, by simp only [AddMemClass.coe_add, mul_add, aux_sym_2020, e₁, e₂]⟩
  | smul c' x hx ih =>
    intro c j
    obtain ⟨u, hu, e⟩ := ih (c * c') j
    exact ⟨u, hu, by rw [e]; simp only [smul_eq_mul, MulMemClass.coe_mul, mul_assoc]⟩

theorem eq_of_ring_hom_lem_33 {κ : Type} [Field κ] (r : m.A V ⊤ →+* κ) (hr : aux_sym_6687 r) (d : ℕ) (D : m.A V ⊤)
    (hD : T.aux_sym_235 d D.1) (j : ℕ) (b : κ) (hb : aux_sym_9604 r j b) (c : m.A V ⊤) (hc : r D * b = r c) :
    ∃ a : m.A V ⊤, T.aux_sym_235 (d + j) a.1 ∧ r D * b = r a := by
  obtain ⟨d₀, a₁, a₂, h1, h2, h_step_21213, hba⟩ := hb
  have hw : c * a₂ - D * a₁ ∈ m.aux_sym_251 V ⊤ := by
    rw [← hr.1]
    rw [map_sub, map_mul, map_mul, ← hc, ← hba]; ring
  obtain ⟨u, hu, h_step_12282⟩ := aux_eq_lem_4268 m V _ hw (d + j + d₀)
  refine ⟨⟨auxDef_9508 T (d + j) c.1, aux_mem_lem_2496 m V c _⟩, aux_lem_33106 T _ _, ?_⟩
  have h_step_47264 : T.aux_sym_235 (d + j + d₀) (D.1 * a₁.1) := by
    have := aux_lem_7986 T hD h1
    rwa [show d + (d₀ + j) = d + j + d₀ by ring] at this
  have e : auxDef_9508 T (d + j + d₀) (c * a₂ - D * a₁).1 = auxDef_9508 T (d + j) c.1 * a₂.1 - D.1 * a₁.1 := by
    rw [show (c * a₂ - D * a₁).1 = a₂.1 * c.1 - D.1 * a₁.1 by push_cast; ring, aux_eq_lem_5635,
      aux_le_lem_9321 T d₀ a₂.1 h2 c.1, if_pos (by omega), Nat.add_sub_cancel,
      aux_eq_lem_11269 T _ _ h_step_47264, if_pos rfl]
    ring
  have hr0 : r u = 0 := (hr.1 u).2 hu
  have hu' : u = ⟨auxDef_9508 T (d + j) c.1, aux_mem_lem_2496 m V c _⟩ * a₂ - D * a₁ :=
    Subtype.ext (h_step_12282.trans (e.trans rfl))
  rw [hu', map_sub, map_mul, map_mul, sub_eq_zero] at hr0
  have h3 : (r D * b) * r a₂ = r ⟨auxDef_9508 T (d + j) c.1, aux_mem_lem_2496 m V c _⟩ * r a₂ := by
    rw [hr0, mul_assoc, hba]
  exact mul_right_cancel₀ h_step_21213 h3

end aux_sym_8097

def ringHomDef_131 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) K π s, m.AuxNs111 K → ∃ (d : ℕ) (D : T.R), T.aux_sym_235 d D ∧
  ∀ K' V p, K ≤ K' → m.AuxNs111 K' → m.aux_sym_8606 V K' π s p → ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), aux_sym_6687 r →
    ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧ ∀ b, r.IsIntegralElem b → ∃ c : m.A V ⊤, r D' * b = r c

theorem aux_lem_2019 (h : ringHomDef_131) : ringHomDef_169 := by
  intro T m K π s hK
  obtain ⟨d, D, hD, H⟩ := h T m K π s hK
  refine ⟨d, D, hD, fun K' V p hKK' hK' hg κ _ r hr => ?_⟩
  obtain ⟨D', hD', aux_sym_8036, hc⟩ := H K' V p hKK' hK' hg κ r hr
  refine ⟨D', hD', aux_sym_8036, fun j b hb hint => ?_⟩
  obtain ⟨c, hc'⟩ := hc b hint
  exact eq_of_ring_hom_lem_33 m V r hr d D' (by rw [hD']; exact hD) j b hb c hc'

section euler
open Polynomial
open scoped Pointwise

theorem aeval_mem_of_poly_alg_hom_lem_2 {R₀ κ : Type} [CommRing R₀] [IsDomain R₀] [IsIntegrallyClosed R₀] [Field κ]
    [Algebra R₀ κ] (hinj : Function.Injective (algebraMap R₀ κ)) (θ : κ) (G : R₀[X]) (hG : G.Monic)
    (h_step_16450 : aeval θ G = 0) (hG' : aeval θ (derivative G) ≠ 0)
    (hgen : ∀ y : κ, ∃ u ∈ Algebra.adjoin R₀ {θ}, ∃ v ∈ Algebra.adjoin R₀ {θ}, v ≠ 0 ∧ y * v = u)
    (b : κ) (hb : IsIntegral R₀ b) : aeval θ (derivative G) * b ∈ Algebra.adjoin R₀ {θ} := by
  have : FaithfulSMul R₀ κ := (faithfulSMul_iff_algebraMap_injective R₀ κ).2 hinj
  letI : Algebra (FractionRing R₀) κ := FractionRing.liftAlgebra R₀ κ
  haveI : IsScalarTower R₀ (FractionRing R₀) κ := FractionRing.isScalarTower_liftAlgebra R₀ κ
  have hθ : IsIntegral R₀ θ := ⟨G, hG, h_step_16450⟩
  obtain ⟨H, hH⟩ := minpoly.isIntegrallyClosed_dvd hθ h_step_16450
  have aux_sym_7333 : aeval θ (minpoly R₀ θ) = 0 := minpoly.aeval R₀ θ
  have aux_sym_2511 : aeval θ (derivative G) = aeval θ (derivative (minpoly R₀ θ)) * aeval θ H := by
    rw [hH, derivative_mul, map_add, map_mul, map_mul, aux_sym_7333, zero_mul, add_zero]
  have hM' : aeval θ (derivative (minpoly R₀ θ)) ≠ 0 := by
    intro h; apply hG'; rw [aux_sym_2511, h, zero_mul]
  have aux_sym_8077 : aeval θ (derivative (minpoly (FractionRing R₀) θ)) = aeval θ (derivative (minpoly R₀ θ)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing R₀) hθ, derivative_map,
      aeval_map_algebraMap]
  have h_step_8588 : IsIntegral (FractionRing R₀) θ := hθ.tower_top
  have htop : Algebra.adjoin (FractionRing R₀) {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_8588.isAlgebraic, eq_top_iff]
    intro y _
    obtain ⟨u, hu, v, aux_sym_6589, aux_sym_10642, hyv⟩ := hgen y
    have hle : Algebra.adjoin R₀ {θ} ≤
        (IntermediateField.adjoin (FractionRing R₀) {θ}).toSubalgebra.restrictScalars R₀ := by
      rw [Algebra.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      exact IntermediateField.mem_adjoin_simple_self (FractionRing R₀) θ
    have hy : y = u * v⁻¹ := by rw [← hyv, mul_assoc, mul_inv_cancel₀ aux_sym_10642, mul_one]
    rw [hy]
    exact (IntermediateField.adjoin (FractionRing R₀) {θ}).mul_mem (hle hu)
      ((IntermediateField.adjoin (FractionRing R₀) {θ}).inv_mem (hle aux_sym_6589))
  have h_step_28875 : IntermediateField.adjoin (FractionRing R₀) {θ} = ⊤ := by
    rw [← IntermediateField.toSubalgebra_inj, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_8588.isAlgebraic,
      htop, IntermediateField.top_toSubalgebra]
  haveI : FiniteDimensional (FractionRing R₀) κ := by
    have h1 := IntermediateField.adjoin.finiteDimensional h_step_8588
    rw [h_step_28875] at h1
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have h_step_7711 : IsSeparable (FractionRing R₀) θ := by
    apply (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible h_step_8588)).2
    intro h0
    apply hM'
    rw [← aux_sym_8077, h0, map_zero]
  haveI : Algebra.IsSeparable (FractionRing R₀) κ := by
    haveI h2 := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (FractionRing R₀) κ).2 h_step_7711
    refine ⟨fun y => ?_⟩
    have hy : y ∈ IntermediateField.adjoin (FractionRing R₀) {θ} := by rw [h_step_28875]; trivial
    have h3 := Algebra.IsSeparable.isSeparable (FractionRing R₀) (⟨y, hy⟩ : IntermediateField.adjoin (FractionRing R₀) {θ})
    unfold IsSeparable at h3 ⊢
    rwa [IntermediateField.minpoly_eq] at h3
  have key := traceForm_dualSubmodule_adjoin R₀ (FractionRing R₀) htop hθ
  have h_step_33701 : b ∈ (Algebra.traceForm (FractionRing R₀) κ).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin R₀ {θ})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have hint : IsIntegral R₀ (b * a) := hb.mul (adjoin_le_integralClosure hθ ha)
    have aux_sym_6778 := Algebra.isIntegral_trace (L := FractionRing R₀) hint
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 aux_sym_6778
    rw [Submodule.mem_one]
    exact ⟨c, by rw [hc, Algebra.traceForm_apply]⟩
  rw [key] at h_step_33701
  obtain ⟨a, ha, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h_step_33701
  have e : aeval θ (derivative G) *
      ((aeval θ (derivative (minpoly (FractionRing R₀) θ)))⁻¹ • a) = aeval θ H * a := by
    rw [aux_sym_8077, smul_eq_mul, aux_sym_2511]
    field_simp
  rw [e]
  exact Subalgebra.mul_mem _ (Polynomial.aeval_mem_adjoin_singleton R₀ θ) ha

end euler

end aux_sym_6671.AuxNs64
