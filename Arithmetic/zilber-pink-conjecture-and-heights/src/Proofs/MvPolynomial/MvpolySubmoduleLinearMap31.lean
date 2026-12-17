import Proofs.MvPolynomial.MvpolyPolySubmoduleLe7

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.AuxNs2731
open MvPolynomial AuxNs222
open aux_sym_9078.F

variable {A ι : Type} {𝓕 : ℕ → Set (A → ℂ)} {Z Z' : Set A} {V : Set (A → ℂ)} {m m' w w₀ k a b : ℕ} {f s : A → ℂ}
theorem aux_lem_22866 [Fintype ι] (g : ι → A → ℂ) (h : ∀ i, g i ∈ V) (l : ∀ c : ι → ℂ, (∀ y ∈ Z, ∑ i, c i * g i y = 0) → c = 0)
    (e : m ≤ Fintype.card ι) : aux_sym_1561 V Z m := by
  classical
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin m).trans_le e)
  refine ⟨g ∘ j, fun _ => h _, fun c z => funext fun i => ?_⟩
  have := l (Function.extend j c 0) fun y hy => .trans ?_ (z y hy)
  · simpa [j.injective.extend_apply] using congrFun this (j i)
  · refine (Fintype.sum_of_injective j j.injective _ _ (fun i hi => ?_) fun i => ?_).symm
    · rw [Function.extend_apply' _ _ _ hi]; simp
    · rw [j.injective.extend_apply]; rfl
theorem aux_lem_27824 (h : aux_sym_1561 V Z m) (e : m' ≤ m) : aux_sym_1561 V Z m' :=
  let ⟨g, a, b⟩ := h; aux_lem_22866 g a b (by rwa [Fintype.card_fin])
theorem aux_sym_3675 (h : aux_sym_1561 V Z' m) (e : Z' ⊆ Z) : aux_sym_1561 V Z m := let ⟨g, a, b⟩ := h; ⟨g, a, fun c z => b c fun y m => z y (e m)⟩
theorem aux_sym_85 : aux_decl_267 V Z m ↔ ¬ aux_sym_1561 V Z (m + 1) := by
  refine ⟨fun h h' => absurd (aux_le_lem_4908 h' h) (by omega), fun h g a => by_contra fun c => h ⟨g, a, fun x z => ?_⟩⟩
  exact by_contra fun n => c ⟨x, n, z⟩
theorem aux_lem_29511 (h : aux_decl_267 V Z m) (e : m ≤ m') (e' : Z' ⊆ Z) : aux_decl_267 V Z' m' :=
  aux_sym_85.2 fun c => absurd (aux_le_lem_4908 (aux_sym_3675 c e') h) (by omega)
theorem aux_sym_9741 : aux_sym_1561 V Z 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ => Subsingleton.elim _ _⟩
def aux_sym_6166 (𝓕 : ℕ → Set (A → ℂ)) (Z : Set A) (f : A → ℂ) : Prop := ∀ k, ∀ g ∈ 𝓕 k, (∀ y ∈ Z, f y * g y = 0) → ∀ y ∈ Z, g y = 0
section
variable (G : AuxStruct114 𝓕)
include G
theorem aux_sym_113 [Fintype ι] {g : ι → A → ℂ} (h : ∀ i, g i ∈ 𝓕 k) (c : ι → ℂ) : (fun y => ∑ i, c i * g i y) ∈ 𝓕 k := by
  have := (aux_sym_60 G k).sum_mem (t := Finset.univ) fun i _ => (aux_sym_60 G k).smul_mem (c i) (h i)
  exact (funext fun y => by simp : ∑ i, c i • g i = fun y => ∑ i, c i * g i y) ▸ this
theorem aux_sym_302 (hf : f ∈ 𝓕 w) (n : aux_sym_6166 𝓕 Z f) (e : Z' ⊆ Z) (z : ∀ y ∈ Z', f y = 0) (h : aux_sym_1561 (𝓕 k) Z a) (h' : aux_sym_1561 (𝓕 (w + k)) Z' b) :
    aux_sym_1561 (𝓕 (w + k)) Z (a + b) := by
  obtain ⟨g, g1, g2⟩ := h
  obtain ⟨t, t1, t2⟩ := h'
  refine aux_lem_22866 (Sum.elim (fun i => f * g i) t) (by rintro (i | i); exacts [G.mul _ _ _ hf _ (g1 i), t1 i]) (fun c l => ?_) (by simp)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.mul_apply] at l
  have r : (fun i => c (.inr i)) = 0 := t2 _ fun y m => by simpa [z y m] using l y (e m)
  have q : (fun i => c (.inl i)) = 0 := g2 _ (n k _ (aux_sym_113 G g1 _) fun y m => by
    have := l y m
    simp only [show ∀ i, c (.inr i) = 0 from congrFun r, zero_mul, Finset.sum_const_zero, add_zero] at this
    rw [Finset.mul_sum, ← this]; exact Finset.sum_congr rfl fun _ _ => by ring)
  funext i; rcases i with i | i
  exacts [congrFun q i, congrFun r i]
theorem up (hf : f ∈ 𝓕 w) (n : aux_sym_6166 𝓕 Z f) (h : aux_sym_1561 (𝓕 k) Z a) (i : ℕ) : aux_sym_1561 (𝓕 (i * w + k)) Z a := by
  induction i with
  | zero => simpa using h
  | succ i ih => rw [show (i + 1) * w + k = w + (i * w + k) by ring]; exact aux_sym_302 G hf n (Set.empty_subset _) (by simp) ih aux_sym_9741
theorem aux_decl_49 (hf : f ∈ 𝓕 w) (n : aux_sym_6166 𝓕 Z f) (e : Z' ⊆ Z) (z : ∀ y ∈ Z', f y = 0) (p : 0 < w₀) (i : ℕ)
    (h : ∀ j ≤ i, aux_sym_1561 (𝓕 (j * w * w₀ + k)) Z' b) : aux_sym_1561 (𝓕 (i * w * w₀ + k)) Z (i * b) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  induction i with
  | zero => simpa using aux_sym_9741
  | succ i ih =>
    have q : (i + 1) * w * v.succ + k = w + (v * w + (i * w * v.succ + k)) := by rw [Nat.succ_eq_add_one]; ring
    have := h _ le_rfl
    rw [q] at this ⊢
    rw [add_one_mul]
    exact aux_sym_302 G hf n e z (up G hf n (ih fun j hj => h j (by omega)) v) this
end

theorem aux_sym_23 : AuxNs4361 := by
  intro A 𝓕 Z Z' f s w w₀ e δ G l p p₀ hf hs z n
  have c := fun k b (h : aux_sym_1561 (𝓕 k) Z' b) i => aux_decl_49 G hf (fun k g m => (n k g m).1) l z p₀ i
    fun j _ => up G hs (fun k g m => (n k g m).2) h (j * w)
  refine ⟨fun d k => aux_sym_85.2 fun h => absurd (aux_le_lem_4908 (c _ _ h (k + 1)) (d _)) (not_le.2 ?_), fun d => ?_⟩
  · rw [show (k + 1) * w * w₀ + k + 1 = (w * w₀ + 1) * (k + 1) by ring, mul_pow, pow_succ (k + 1)]
    nlinarith
  · refine Set.eq_empty_of_forall_notMem fun y m => absurd (aux_le_lem_4908 (c 0 1 ⟨fun _ _ => 1, fun _ => G.aux_sym_2745 1, fun a q => ?_⟩ (δ + 1))
      (d _)) (by simp)
    funext i; simpa [Subsingleton.elim i 0] using q y m

theorem AuxNs4805.nz (h : AuxNs4805 𝓕 Z) (hf : f ∈ 𝓕 w) (n : ∃ y ∈ Z, f y ≠ 0) : aux_sym_6166 𝓕 Z f := fun k g m z =>
  (h.2 _ _ _ hf _ m z).resolve_left fun c => let ⟨y, a, b⟩ := n; b (c y a)
theorem aux_sym_3364 : mvpolyComplexEvalDef_34 := by
  refine fun e => ⟨e.factorial + 3 * e + 4, fun A 𝓕 Z π f w κ δ G I d p hπ ind hf n => by_contra fun c => ?_⟩
  push Not at c
  have m0 := G.mul _ _ _ hf _ (hπ 0)
  have n0 : ∃ y ∈ Z, (f * fun y => π y 0) y ≠ 0 := by_contra fun q => by
    push Not at q
    exact X_ne_zero (0 : Fin (e + 1)) (ind 1 _ (isHomogeneous_X _ _) fun y m => by simpa using AuxNs4805.nz I hf n _ _ (hπ 0) q y m)
  obtain ⟨T, hT⟩ : ∃ T, T = w + κ + δ + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = e.factorial * δ * (2 * ((κ + w) * w) + 1) ^ e + 1 := ⟨_, rfl⟩
  have aux_sym_8407 : M ≤ T ^ (e.factorial + 3 * e + 1) := by
    have t1 : e.factorial < T ^ e.factorial := Nat.lt_pow_self (by omega)
    have t2 : 2 * ((κ + w) * w) + 1 ≤ T ^ 3 := by
      have : (κ + w) * w ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
      have : 3 * (T * T) ≤ T * (T * T) := Nat.mul_le_mul_right _ (by omega)
      have : 0 < T * T := Nat.mul_pos (by omega) (by omega)
      rw [pow_three]; omega
    rw [hM, pow_succ, pow_add, pow_mul, mul_right_comm (T ^ _)]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul'' t1 (by omega)) (Nat.pow_le_pow_left t2 _) (Nat.pow_pos (Nat.pow_pos (by omega)))
  have := aux_le_lem_4908 (aux_decl_49 (k := M * (κ + w) * w) (b := (M + e).choose e) G m0 (AuxNs4805.nz I m0 n0) (Set.sep_subset Z fun y => f y = 0)
    (fun y m => by simp [m.2]) p M fun j hj => ?_) (d _)
  · have u := Nat.pow_succ_le_ascFactorial (M + 1) e
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at u
    have v : (M * (κ + w) * w + M * (κ + w) * w + 1) ^ e ≤ (2 * ((κ + w) * w) + 1) ^ e * (M + 1) ^ e := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le ((κ + w) * w), Nat.zero_le M]) _
    have x : M * (M + 1) ^ e ≤ (M - 1) * (M + 1) ^ e := calc
      _ ≤ e.factorial * (M * (M + e).choose e) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ u
      _ ≤ e.factorial * (δ * _) := Nat.mul_le_mul_left _ (this.trans (Nat.mul_le_mul_left _ v))
      _ = _ := by rw [← mul_assoc, ← mul_assoc]; congr 1; omega
    have := Nat.le_of_mul_le_mul_right x (by positivity)
    omega
  rw [show j * (κ + w) * w + M * (κ + w) * w = w * ((j + M) * (κ + w)) + 0 by ring]
  refine aux_lem_27824 (of_mvpoly_complex_lem_71 G (π := fun i y => π y i) hπ (g := fun _ : Fin 1 => fun _ => 1) (fun _ => G.aux_sym_2745 1) fun a q z => ?_) ?_
  · refine funext fun i => by_contra fun r => ?_
    obtain ⟨y, m, u, v⟩ := c _ (a i) (calc
      _ ≤ T * M * T := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ T * T ^ (e.factorial + 3 * e + 1) * T := by gcongr
      _ = T ^ (e.factorial + 3 * e + 3) := by ring
      _ ≤ _ := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)) r (q i)
    exact v (by simpa [ev, Subsingleton.elim i 0] using z y ⟨m, u⟩)
  · rw [one_mul]
    exact Nat.choose_le_choose _ (Nat.add_le_add_right (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))) _)

theorem aux_sym_7835 (U : Submodule ℂ (A → ℂ)) {𝒞 : Set (Set A)} (h : 𝒞.Finite) (n : ∀ C ∈ 𝒞, ∃ t ∈ U, ∃ y ∈ C, t y ≠ 0) :
    ∃ t ∈ U, ∀ C ∈ 𝒞, ∃ y ∈ C, t y ≠ 0 := by
  haveI := h.to_subtype
  choose t a y b c using fun C : 𝒞 => n C C.2
  obtain ⟨x, m, q⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists U (fun C => LinearMap.proj (y C)) fun C => ⟨t C, a C, c C⟩
  exact ⟨x, m, fun C hC => ⟨_, b ⟨C, hC⟩, q ⟨C, hC⟩⟩⟩
variable {κ : Type} {X W : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {k₀ : ℕ}
theorem aux_subset_lem_165 (h : aux_sym_223 X V W) : W ⊆ X := by obtain ⟨T, -, rfl⟩ := h; exact Set.sep_subset _ _
section
variable (M : MvpolyComplexFinsetStruct X θ 𝒯 𝓕 k₀)
include M
theorem aux_decl_54 (hf : f ∈ 𝓕 w) : ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous w ∧ ∀ y ∈ X, f y = 0 ↔ eval (θ y) P = 0 := by
  obtain ⟨P, a, b⟩ := M.full w _ (mul_comm w k₀ ▸ aux_sym_9569 M.aux_sym_8744 hf k₀)
  exact ⟨P, a, fun y m => by rw [← b y m, Pi.pow_apply, pow_eq_zero_iff M.aux_sym_5355.2.1.ne']⟩
theorem aux_sym_364 (hf : f ∈ 𝓕 w) : aux_sym_223 X (aux_sym_4243 θ) {y ∈ X | f y = 0} := by
  obtain ⟨P, a, b⟩ := aux_decl_54 M hf
  exact ⟨{fun y => eval (θ y) P}, by rintro _ rfl; exact ⟨w, P, a, fun _ => trivial, rfl⟩,
    Set.ext fun y => and_congr_right fun m => by simp [b y m]⟩
theorem aux_lem_25487 (h : auxDef_14139 X (aux_sym_4243 θ) W) : AuxNs4805 𝓕 W := ⟨h.2.1, fun _ _ _ a _ b z =>
  (h.2.2 _ _ (aux_sym_364 M a) (aux_sym_364 M b) fun y m => (mul_eq_zero.1 (z y m)).imp (⟨aux_subset_lem_165 h.1 m, ·⟩) (⟨aux_subset_lem_165 h.1 m, ·⟩)).imp
    (fun c _ m => (c m).2) fun c _ m => (c m).2⟩
theorem aux_mem_lem_1523 (hf : f ∈ aux_sym_4243 θ) : ∃ d, f ∈ 𝓕 (k₀ * d) := by
  obtain ⟨d, P, a, -, rfl⟩ := hf
  exact ⟨d, funext (ev (fun i y => θ y i) P) ▸ aux_sym_208 M.aux_sym_8744 M.aux_sym_5355.2.2 a⟩
theorem aux_lem_30099 {𝒞 : Set (Set A)} (h : ∀ C ∈ 𝒞, auxDef_14139 X (aux_sym_4243 θ) C) (hf : f ∈ 𝓕 w) (n : ∀ C ∈ 𝒞, ∃ y ∈ C, f y ≠ 0) :
    aux_sym_6166 𝓕 (⋃₀ 𝒞) f := fun k g m z _ ⟨C, a, b⟩ => AuxNs4805.nz (aux_lem_25487 M (h C a)) hf (n C a) k g m (fun y c => z y ⟨C, a, c⟩) _ b
theorem aux_sym_10479 {Y : Set A} (hY : aux_sym_223 X (aux_sym_4243 θ) Y) (l : W ⊆ X) (n : ¬ W ⊆ Y) :
    ∃ d, ∀ d' ≥ d, ∃ χ ∈ 𝓕 (k₀ * d'), (∀ y ∈ Y, χ y = 0) ∧ ∃ y ∈ W, χ y ≠ 0 := by
  obtain ⟨T, a, rfl⟩ := hY
  obtain ⟨y, m, q⟩ := Set.not_subset.1 n
  obtain ⟨g, g1, g2⟩ : ∃ g ∈ T, g y ≠ 0 := by_contra fun c => q ⟨l m, by simpa using c⟩
  obtain ⟨d, hd⟩ := aux_mem_lem_1523 M (a g1)
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (M.aux_sym_5355.1.ne y (l m))
  refine ⟨d, fun d' e => ⟨g * (θ · c) ^ (d' - d), ?_, fun x hx => by simp [hx.2 g g1], y, m, mul_ne_zero g2 (pow_ne_zero _ hc)⟩⟩
  rw [show k₀ * d' = k₀ * d + k₀ * (d' - d) by rw [← mul_add, Nat.add_sub_cancel' e]]
  exact M.aux_sym_8744.mul _ _ _ hd _ (aux_sym_9569 M.aux_sym_8744 (M.aux_sym_5355.2.2 c) _)
end

theorem add (n1 : aux_sym_10678) (aux_sym_6806 : aux_sym_8323) : sumDef_188 := by
  intro A κ _ X θ 𝒯 𝓕 k₀ M N W hW inj
  have c := fun i => (n1 _ _ _ (aux_sym_6806 _ _ _ _ _ M.aux_sym_5355.1).1).2.2.1 (W '' {j | j ≠ i}) (Set.toFinite _) (by rintro _ ⟨j, -, rfl⟩; exact (hW j).1)
  choose d hd using fun i => aux_sym_10479 M (c i).1 (aux_subset_lem_165 (hW i).1) fun l => by
    obtain ⟨_, ⟨j, a, rfl⟩, b⟩ := (c i).2 _ (hW i) l
    exact a (inj _ _ b).symm
  choose χ x1 aux_sym_9368 aux_sym_9616 using fun i => hd i _ (Finset.le_sup (f := d) (Finset.mem_univ i))
  refine ⟨k₀ * Finset.univ.sup d, fun k m h => ?_⟩
  choose g g1 g2 using h
  refine aux_lem_22866 (fun p : Σ i, Fin (m i) => g p.1 p.2 * χ p.1) (fun p => M.aux_sym_8744.mul _ _ _ (g1 _ _) _ (x1 _)) (fun a z => ?_) (by simp)
  funext ⟨i, t⟩
  refine congrFun (g2 i (fun t => a ⟨i, t⟩) (AuxNs4805.nz (aux_lem_25487 M (hW i)) (x1 i) (aux_sym_9616 i) _ _ (aux_sym_113 M.aux_sym_8744 (g1 i) _) fun y q => ?_)) t
  rw [← z y (Set.mem_iUnion.2 ⟨i, q⟩), Fintype.sum_sigma, Finset.sum_eq_single i (fun j _ n => ?_) (by simp), Finset.mul_sum]
  · exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.mul_apply]; ring
  · simp [aux_sym_9368 j y ⟨_, ⟨i, n.symm, rfl⟩, q⟩]

theorem aux_le_lem_1020 [Fintype κ] (aux_sym_5555 : AuxNs452) (aux_sym_6806 : aux_sym_8323) (aux_sym_5271 : mvpolyIdealComplexDef_40) (M : MvpolyComplexFinsetStruct X θ 𝒯 𝓕 k₀) {C : Set A} (hC : auxDef_14139 X (aux_sym_4243 θ) C) (hf : f ∈ 𝓕 w)
    (h : Maximal (fun W => auxDef_14139 X (aux_sym_4243 θ) W ∧ W ⊆ {y ∈ C | f y = 0}) W) : dim X (aux_sym_4243 θ) C ≤ dim X (aux_sym_4243 θ) W + 1 := by
  obtain ⟨P, p1, p2⟩ := aux_decl_54 M hf
  obtain ⟨y, m⟩ := h.1.1.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (M.aux_sym_5355.1.ne y (aux_subset_lem_165 h.1.1.1 m))
  obtain ⟨a, b⟩ := (aux_sym_5555 _ _ _ _ _ M.aux_sym_5355.1).2 c
  obtain ⟨a1, a2, -⟩ := a C hC ⟨y, (h.1.2 m).1, hc⟩
  obtain ⟨aux_sym_8407, aux_sym_6691, T, aux_sym_5404, aux_sym_9087⟩ := a W h.1.1 ⟨y, m, hc⟩
  have aux_sym_5420 : ∀ {Y Y' : Set A}, Y ⊆ Y' → aux_sym_3151 θ c Y' ≤ aux_sym_3151 θ c Y := fun l =>
    vanishingIdeal_anti_mono (Set.image_mono fun _ q => ⟨l q.1, q.2⟩)
  have hn : ∀ {I J : Ideal _}, I ≤ J → aux_decl_106 X θ J ⊆ aux_decl_106 X θ I := fun l _ q => ⟨q.1, fun R r => q.2 R (l r)⟩
  have le : aux_sym_3151 θ c C ⊔ Ideal.span {P} ≤ aux_sym_3151 θ c W := sup_le (aux_sym_5420 fun _ q => (h.1.2 q).1) (by
    rw [Ideal.span_singleton_le_iff_mem]
    rintro _ ⟨x, ⟨q, -⟩, rfl⟩
    have := aux_sym_10448 p1 (θ x) (θ x c)⁻¹
    rw [show aeval (θ x) P = 0 from (p2 x (aux_subset_lem_165 h.1.1.1 q)).1 (h.1.2 q).2, zero_mul] at this
    exact this)
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := Ideal.exists_minimalPrimes_le le
  have l1 := le_sup_left.trans aux_sym_1323.1.2
  obtain ⟨s1, s2⟩ := (b Q ((aux_sym_5420 (aux_subset_lem_165 hC.1)).trans l1)).2 aux_sym_1323.1.1 ⟨T, aux_sym_5404, fun r => aux_sym_9087 (aux_sym_1492 r)⟩
  have e := h.eq_of_le ⟨s1, fun x r => ⟨a2 ▸ hn l1 r, (p2 x r.1).2
    (r.2 P (aux_sym_1323.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self P))) _ p1)⟩⟩ (aux_sym_6691 ▸ hn aux_sym_1492)
  rw [(aux_sym_6806 _ _ _ _ _ M.aux_sym_5355.1).2 C c hC ⟨y, (h.1.2 m).1, hc⟩, (aux_sym_6806 _ _ _ _ _ M.aux_sym_5355.1).2 W c h.1.1 ⟨y, m, hc⟩, e, s2]
  exact aux_sym_5271 _ _ _ _ a1 aux_sym_1323

theorem aux_sym_4609 (n1 : aux_sym_10678) (aux_sym_5555 : AuxNs452) (aux_sym_6806 : aux_sym_8323) (aux_sym_5271 : mvpolyIdealComplexDef_40) : auxDef_8517 := by
  intro A κ _ X θ 𝒯 𝓕 k₀ M Z T w w₀ δ e aux_sym_5944 d hT p p₀ bp
  obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, -⟩ := n1 _ _ _ (aux_sym_6806 _ _ _ _ _ M.aux_sym_5355.1).1
  generalize hr : dim X (aux_sym_4243 θ) Z = r at d
  have key : ∀ j e, e + j = r → ∃ Y, aux_sym_223 X (aux_sym_4243 θ) Y ∧ aux_sym_235 𝓕 Y e (δ * (w * w₀ + 1) ^ (r * j)) ∧
      (∀ C, Maximal (fun W => auxDef_14139 X (aux_sym_4243 θ) W ∧ W ⊆ Y) C → e ≤ dim X (aux_sym_4243 θ) C) ∧ Y ⊆ Z ∧ ∀ W, dim X (aux_sym_4243 θ) W ≤ e →
        Maximal (fun W => auxDef_14139 X (aux_sym_4243 θ) W ∧ W ⊆ {y ∈ Z | ∀ f ∈ T, f y = 0}) W → W ⊆ Y := by
    intro j
    induction j with
    | zero =>
      rintro e rfl
      exact ⟨Z, aux_sym_5944.1, by simpa using d, fun C h => by rw [h.eq_of_le ⟨aux_sym_5944, subset_rfl⟩ h.1.2]; exact hr.ge, subset_rfl,
        fun W _ h y m => (h.1.2 m).1⟩
    | succ j ih =>
      intro e he
      obtain ⟨Y, aux_sym_2778, y2, h_step_28263, aux_sym_9215, h_step_20990⟩ := ih (e + 1) (by omega)
      obtain ⟨𝒞, hc⟩ : ∃ 𝒞 : Set (Set A), ∀ C, C ∈ 𝒞 ↔ Maximal (fun W => auxDef_14139 X (aux_sym_4243 θ) W ∧ W ⊆ Y) C ∧
        ¬ C ⊆ {y ∈ Z | ∀ f ∈ T, f y = 0} := ⟨{C | _}, fun _ => Iff.rfl⟩
      have aux_sym_4494 : 𝒞.Finite := (aux_sym_4725 Y aux_sym_2778).1.subset fun C h => ((hc C).1 h).1
      have aux_sym_8367 : ∀ C ∈ 𝒞, auxDef_14139 X (aux_sym_4243 θ) C := fun C h => ((hc C).1 h).1.1.1
      have ul : ⋃₀ 𝒞 ⊆ Y := fun y ⟨C, a, b⟩ => ((hc C).1 a).1.1.2 b
      obtain ⟨f, f1, f2⟩ := aux_sym_7835 (Submodule.span ℂ T) aux_sym_4494 fun C h => by
        obtain ⟨y, m, q⟩ := Set.not_subset.1 ((hc C).1 h).2
        obtain ⟨g, g1, g2⟩ : ∃ g ∈ T, g y ≠ 0 := by_contra fun c => q ⟨aux_sym_9215 (ul ⟨C, h, m⟩), by simpa using c⟩
        exact ⟨g, Submodule.subset_span g1, y, m, g2⟩
      have hf : f ∈ 𝓕 w := (Submodule.span_le (p := aux_sym_60 M.aux_sym_8744 w)).2 hT f1
      obtain ⟨u1, aux_sym_8753⟩ := aux_sym_5959 𝒞 aux_sym_4494 fun C h => (aux_sym_8367 C h).1
      have c' := aux_sym_7635 _ _ u1 (aux_sym_364 M hf)
      obtain ⟨s, s1, s2⟩ := aux_sym_7835 (aux_sym_60 M.aux_sym_8744 w₀) (aux_sym_4725 _ c').1 fun C h => by
        obtain ⟨y, m⟩ := h.1.1.2.1
        obtain ⟨s, a, b⟩ := bp y (aux_subset_lem_165 h.1.1.1 m)
        exact ⟨s, a, y, m, b⟩
      have aux_sym_1793 := aux_lem_30099 M (fun C h => h.1.1) s1 s2
      rw [← (aux_sym_4725 _ c').2] at aux_sym_1793
      refine ⟨_, c', fun k => aux_lem_29511 ((aux_sym_23 _ _ _ _ f s w w₀ e _ M.aux_sym_8744 Set.inter_subset_left p p₀ hf s1 (fun _ m => m.2.2)
        fun k g m => ⟨aux_lem_30099 M aux_sym_8367 hf f2 k g m, aux_sym_1793 k g m⟩).1 (fun k => aux_lem_29511 (y2 k) le_rfl ul) k) ?_ subset_rfl, fun W h => ?_,
        fun _ m => aux_sym_9215 (ul m.1), fun W l h y m => ⟨?_, aux_subset_lem_165 h.1.1.1 m, ?_⟩⟩
      · rw [mul_assoc δ, ← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by rw [mul_add]; omega)))
      · obtain ⟨C, a, b⟩ := aux_sym_8753 W h.1.1 fun _ m => (h.1.2 m).1
        have := aux_le_lem_1020 aux_sym_5555 aux_sym_6806 aux_sym_5271 M (aux_sym_8367 C a) hf ⟨⟨h.1.1, fun _ m => ⟨b m, (h.1.2 m).2.2⟩⟩, fun W' q l =>
          h.2 ⟨q.1, fun _ m => ⟨⟨C, a, (q.2 m).1⟩, aux_subset_lem_165 q.1.1 m, (q.2 m).2⟩⟩ l⟩
        have := h_step_28263 C ((hc C).1 a).1
        omega
      · obtain ⟨C, a, b⟩ := (aux_sym_5959 _ (aux_sym_4725 Y aux_sym_2778).1 fun C h => h.1.1.1).2 W h.1.1 ((aux_sym_4725 Y aux_sym_2778).2 ▸ h_step_20990 W (by omega) h)
        refine ⟨C, (hc C).2 ⟨a, fun q => ?_⟩, b m⟩
        have := h_step_28263 C a
        rw [← h.eq_of_le ⟨a.1.1, q⟩ b] at this
        omega
      · exact (Submodule.span_le (p := LinearMap.ker (LinearMap.proj y : (A → ℂ) →ₗ[ℂ] ℂ))).2 (fun g q => (h.1.2 m).2 g q) f1
  by_cases l : e ≤ r
  · obtain ⟨Y, -, y2, -, -, h_step_20990⟩ := key (r - e) e (by omega)
    refine fun k => aux_lem_29511 (y2 k) ?_ fun y ⟨W, a, b⟩ => h_step_20990 W a.1.le a.2 b
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega))))
  · refine fun k g _ => ⟨1, one_ne_zero, fun y ⟨W, a, _⟩ => (l ?_).elim⟩
    exact a.1 ▸ hr ▸ aux_sym_6145 _ _ fun _ m => (a.2.1.2 m).1

end aux_sym_6671.aux_sym_2639.AuxNs2731
