import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix81

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9728
open MvPolynomial Classical
open aux_sym_2639 (complexDef_150 AuxNs5727)

section h_step_54342
variable {D : AuxStruct54}

theorem of_complex_lem_396 {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (hg : D.aux_sym_8435 g) : D.aux_sym_8435 (f + g) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp [e y hy, e' y hy]⟩

theorem of_complex_lem_876 {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (hg : D.aux_sym_8435 g) : D.aux_sym_8435 (f * g) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp [e y hy, e' y hy]⟩

theorem of_complex_lem_517 (c : ℂ) : D.aux_sym_8435 (fun _ => c) := ⟨fun _ => c, differentiableOn_const c, fun _ _ => rfl⟩

theorem of_complex_lem_630 {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (h : Set.EqOn f g D.X) : D.aux_sym_8435 g := by
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨φ, hφ, fun y hy => (h hy).symm.trans (e y hy)⟩

theorem mem_of_complex_lem_151 {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : f ∈ D.aux_sym_4913) (h : Set.EqOn f g D.X) : g ∈ D.aux_sym_4913 := by
  obtain ⟨h1, C, k, b⟩ := hf
  exact ⟨of_complex_lem_630 h1 h, C, k, fun y hy => by rw [← h hy]; exact b y hy⟩

theorem complex_mem_lem_58 (c : ℂ) : (fun _ => c : aux_sym_3583 D.n ℝ → ℂ) ∈ D.aux_sym_4913 :=
  ⟨of_complex_lem_517 c, ‖c‖, 0, fun y _ => by simp⟩

theorem mem_of_complex_lem_8 {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : f ∈ D.aux_sym_4913) (hg : g ∈ D.aux_sym_4913) : f + g ∈ D.aux_sym_4913 := by
  obtain ⟨h1, C, k, b⟩ := hf
  obtain ⟨h2, C', k', b'⟩ := hg
  refine ⟨of_complex_lem_396 h1 h2, |C| + |C'|, k + k', fun y hy => ?_⟩
  have one : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have p1 : (1 + ‖y‖) ^ k ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ one (by omega)
  have p2 : (1 + ‖y‖) ^ k' ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ one (by omega)
  have aux_sym_1323 : 0 ≤ (1 + ‖y‖) ^ k := by positivity
  have aux_sym_1492 : 0 ≤ (1 + ‖y‖) ^ k' := by positivity
  calc ‖(f + g) y‖ = ‖f y + g y‖ := rfl
    _ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖y‖) ^ k + C' * (1 + ‖y‖) ^ k' := add_le_add (b y hy) (b' y hy)
    _ ≤ |C| * (1 + ‖y‖) ^ (k + k') + |C'| * (1 + ‖y‖) ^ (k + k') :=
        add_le_add (mul_le_mul (le_abs_self C) p1 aux_sym_1323 (abs_nonneg C)) (mul_le_mul (le_abs_self C') p2 aux_sym_1492 (abs_nonneg C'))
    _ = (|C| + |C'|) * (1 + ‖y‖) ^ (k + k') := by ring

theorem mem_of_complex_lem_34 {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : f ∈ D.aux_sym_4913) (hg : g ∈ D.aux_sym_4913) : f * g ∈ D.aux_sym_4913 := by
  obtain ⟨h1, C, k, b⟩ := hf
  obtain ⟨h2, C', k', b'⟩ := hg
  refine ⟨of_complex_lem_876 h1 h2, |C| * |C'|, k + k', fun y hy => ?_⟩
  have aux_sym_1323 : 0 ≤ (1 + ‖y‖) ^ k := by have := norm_nonneg y; positivity
  have aux_sym_1492 : 0 ≤ (1 + ‖y‖) ^ k' := by have := norm_nonneg y; positivity
  have c1 : 0 ≤ C * (1 + ‖y‖) ^ k := (norm_nonneg _).trans (b y hy)
  calc ‖(f * g) y‖ = ‖f y‖ * ‖g y‖ := by simp
    _ ≤ (C * (1 + ‖y‖) ^ k) * (C' * (1 + ‖y‖) ^ k') := mul_le_mul (b y hy) (b' y hy) (norm_nonneg _) c1
    _ ≤ (|C| * (1 + ‖y‖) ^ k) * (|C'| * (1 + ‖y‖) ^ k') :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) aux_sym_1323) (mul_le_mul_of_nonneg_right (le_abs_self C') aux_sym_1492)
          ((norm_nonneg _).trans (b' y hy)) (by positivity)
    _ = |C| * |C'| * (1 + ‖y‖) ^ (k + k') := by ring

theorem sum_mem_of_complex_finset_lem_7 {ι : Type} (s : Finset ι) (g : ι → aux_sym_3583 D.n ℝ → ℂ) (h : ∀ i, g i ∈ D.aux_sym_4913) :
    (fun y => ∑ i ∈ s, g i y) ∈ D.aux_sym_4913 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact complex_mem_lem_58 0
  | @insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, g i y) = g a + fun y => ∑ i ∈ s, g i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [e]; exact mem_of_complex_lem_8 (h a) ih

variable (Γ : Subgroup (aux_sym_5527 D.n))

theorem aux_lem_17410 (k : ℕ) : complexDef_150 D Γ k 0 :=
  ⟨complex_mem_lem_58 0, fun _ _ _ _ => by simp⟩

theorem aux_lem_14141 : complexDef_150 D Γ 0 (fun _ => 1) := ⟨complex_mem_lem_58 1, fun _ _ _ _ => by simp⟩

theorem of_complex_lem_109 {k : ℕ} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : complexDef_150 D Γ k f) (hg : complexDef_150 D Γ k g) : complexDef_150 D Γ k (f + g) :=
  ⟨mem_of_complex_lem_8 hf.1 hg.1, fun γ hγ y hy => by simp [hf.2 γ hγ y hy, hg.2 γ hγ y hy, mul_add]⟩

theorem of_complex_lem_741 {k : ℕ} (c : ℂ) {f : aux_sym_3583 D.n ℝ → ℂ} (hf : complexDef_150 D Γ k f) : complexDef_150 D Γ k (c • f) := by
  refine ⟨?_, fun γ hγ y hy => by rw [Pi.smul_apply, Pi.smul_apply, hf.2 γ hγ y hy, smul_eq_mul, smul_eq_mul]; ring⟩
  have : c • f = (fun _ => c) * f := by funext y; simp
  rw [this]; exact mem_of_complex_lem_34 (complex_mem_lem_58 c) hf.1

theorem of_complex_lem_136 {a b : ℕ} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : complexDef_150 D Γ a f) (hg : complexDef_150 D Γ b g) : complexDef_150 D Γ (a + b) (f * g) :=
  ⟨mem_of_complex_lem_34 hf.1 hg.1, fun γ hγ y hy => by
    rw [Pi.mul_apply, Pi.mul_apply, hf.2 γ hγ y hy, hg.2 γ hγ y hy, pow_add]; ring⟩

theorem of_subgroup_complex_lem_7 {Γ' : Subgroup (aux_sym_5527 D.n)} (hΓ : Γ' ≤ Γ) {k : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} (hf : complexDef_150 D Γ k f) :
    complexDef_150 D Γ' k f := ⟨hf.1, fun γ hγ => hf.2 γ (hΓ hγ)⟩

theorem iff_of_complex_lem_80 {M k : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} : D.AuxStruct153 M k f ↔ complexDef_150 D (D.aux_sym_5807 M) k f := Iff.rfl

theorem aux_eq_lem_2286 (y : aux_sym_3583 D.n ℝ) : aux_sym_47 (1 : aux_sym_5527 D.n) y = y := by
  simp [aux_sym_47]

theorem aux_eq_lem_4882 (a b : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_47 (a * b) y = aux_sym_47 a (aux_sym_47 b y) := by
  simp only [aux_sym_47, Units.val_mul]
  rw [Matrix.mulVec_mulVec]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem aux_eq_lem_7289 {M : ℕ} {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) : aux_sym_47 γ '' D.X = D.X := by
  unfold AuxStruct54.aux_sym_5807 at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx.1.2
  | one => ext y; simp [aux_eq_lem_2286]
  | mul a b _ _ ha hb =>
    rw [show aux_sym_47 (a * b) = aux_sym_47 a ∘ aux_sym_47 b from funext (aux_eq_lem_4882 a b), Set.image_comp, hb, ha]
  | inv a _ ha =>
    calc aux_sym_47 a⁻¹ '' D.X = aux_sym_47 a⁻¹ '' (aux_sym_47 a '' D.X) := by rw [ha]
      _ = D.X := by
        rw [Set.image_image]
        simp [← aux_eq_lem_4882, aux_eq_lem_2286]

theorem aux_mem_lem_627 {M : ℕ} {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : aux_sym_47 γ y ∈ D.X := by
  rw [← aux_eq_lem_7289 h]; exact ⟨y, hy, rfl⟩

end h_step_54342

section h_step_26467
variable {D : AuxStruct54} {M w : ℕ}

def aux_sym_2914 (F : D.X × ℂ → ℂ) (t : ℂ) (y : aux_sym_3583 D.n ℝ) : ℂ := if h : y ∈ D.X then F (⟨y, h⟩, t) else 0

theorem aux_eq_lem_5883 (r : aux_sym_7723 D M w) : aux_sym_262 r = aux_sym_2914 r.1 1 := rfl

def complexSumDef_18 (D : AuxStruct54) (F : D.X × ℂ → ℂ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (g : ι → aux_sym_3583 D.n ℝ → ℂ),
  (∀ i, g i ∈ D.aux_sym_4913) ∧ ∀ p, F p = ∑ i, p.2 ^ e i * g i p.1

theorem of_complex_lem_442 {F : D.X × ℂ → ℂ} (hF : F ∈ aux_sym_7723 D M w) : complexSumDef_18 D F := by
  unfold aux_sym_7723 at hF
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, f, hf, rfl⟩ := hx
    exact ⟨Unit, inferInstance, fun _ => k, fun _ => f, fun _ => hf.1, fun p => by simp [hat]⟩
  | algebraMap c =>
    exact ⟨Unit, inferInstance, fun _ => 0, fun _ _ => c, fun _ => complex_mem_lem_58 c, fun p => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, e, g, hg, hx⟩ := hx
    obtain ⟨ι', _, e', g', hg', hy⟩ := hy
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim e e', Sum.elim g g', by rintro (i | i) <;> simp [hg, hg'],
      fun p => by simp [hx, hy, Fintype.sum_sum_type]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, e, g, hg, hx⟩ := hx
    obtain ⟨ι', _, e', g', hg', hy⟩ := hy
    refine ⟨ι × ι', inferInstance, fun q => e q.1 + e' q.2, fun q => g q.1 * g' q.2,
      fun q => mem_of_complex_lem_34 (hg _) (hg' _), fun p => ?_⟩
    rw [Pi.mul_apply, hx, hy, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.mul_apply, pow_add]; ring

theorem mem_of_complex_lem_30 {F : D.X × ℂ → ℂ} (h : complexSumDef_18 D F) (t : ℂ) : aux_sym_2914 F t ∈ D.aux_sym_4913 := by
  obtain ⟨ι, _, e, g, hg, hF⟩ := h
  have hs : (fun y => ∑ i ∈ Finset.univ, (fun i y => t ^ e i * g i y) i y) ∈ D.aux_sym_4913 :=
    sum_mem_of_complex_finset_lem_7 _ _ fun i => (mem_of_complex_lem_34 (complex_mem_lem_58 (t ^ e i)) (hg i) :)
  exact mem_of_complex_lem_151 hs fun y hy => by simp [aux_sym_2914, hy, hF]

theorem eq_zero_of_complex_lem_36 {F : D.X × ℂ → ℂ} (h : complexSumDef_18 D F) (A : Set ℂ) (hA : A.Infinite)
    (hz : ∀ t ∈ A, ∀ y, F (y, t) = 0) : F = 0 := by
  obtain ⟨ι, _, e, g, hg, hF⟩ := h
  funext p
  let P : Polynomial ℂ := ∑ i, Polynomial.C (g i p.1) * Polynomial.X ^ e i
  have ev : ∀ t, P.eval t = F (p.1, t) := fun t => by
    rw [hF]
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have P0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hA.mono fun t ht => by
    show P.IsRoot t
    rw [Polynomial.IsRoot.def, ev]; exact hz t ht p.1)
  have e2 := ev p.2
  rw [P0, Polynomial.eval_zero] at e2
  simpa using e2.symm

theorem aux_lem_9065 (hI : D.auxDef_5201 D.X) : IsDomain (aux_sym_7723 D M w) := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  haveI : Nontrivial (aux_sym_7723 D M w) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun r : aux_sym_7723 D M w => r.1 (⟨D.y₀, hy0⟩, 0)) h
    simp at this⟩⟩
  haveI : NoZeroDivisors (aux_sym_7723 D M w) := ⟨fun {a b} hab => by
    have ha := of_complex_lem_442 a.2
    have hb := of_complex_lem_442 b.2
    have key : ∀ t : ℂ, (∀ y : D.X, a.1 (y, t) = 0) ∨ ∀ y : D.X, b.1 (y, t) = 0 := fun t => by
      have hh := hI _ _ (mem_of_complex_lem_30 ha t).1 (mem_of_complex_lem_30 hb t).1 (fun y hy => by
        have := congrArg (fun r : aux_sym_7723 D M w => r.1 (⟨y, hy⟩, t)) hab
        simpa [aux_sym_2914, hy] using this)
      rcases hh with h | h
      · exact Or.inl fun y => by simpa [aux_sym_2914, y.2] using h y.1 y.2
      · exact Or.inr fun y => by simpa [aux_sym_2914, y.2] using h y.1 y.2
    have hu : {t : ℂ | ∀ y : D.X, a.1 (y, t) = 0} ∪ {t | ∀ y : D.X, b.1 (y, t) = 0} = Set.univ :=
      Set.eq_univ_of_forall key
    have hinf : ({t : ℂ | ∀ y : D.X, a.1 (y, t) = 0} ∪ {t | ∀ y : D.X, b.1 (y, t) = 0}).Infinite := by
      rw [hu]; exact Set.infinite_univ
    rcases Set.infinite_union.1 hinf with h | h
    · exact Or.inl (Subtype.ext ((eq_zero_of_complex_lem_36 ha _ h fun t ht y => ht y).trans (ZeroMemClass.coe_zero _).symm))
    · exact Or.inr (Subtype.ext ((eq_zero_of_complex_lem_36 hb _ h fun t ht y => ht y).trans (ZeroMemClass.coe_zero _).symm))⟩
  exact NoZeroDivisors.to_isDomain _

theorem aux_eq_lem_7409 (n : ℕ) : aux_sym_4713 (⊤ : aux_sym_5898 n) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, Submodule.mem_top, ?_⟩)
  funext j; simp only [aux_sym_8218]; split_ifs <;> simp

theorem aux_lem_13052 (h5 : F.aux_sym_3740) (D : AuxStruct54) : D.auxDef_5201 D.X := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have aux_sym_9307 : D.aux_sym_5787 ⊤ D.y₀ := ⟨hy0, fun _ _ _ _ => Submodule.mem_top, fun _ _ => by
    rw [aux_eq_lem_7409]; exact Submodule.mem_top⟩
  have h := (h5 D ⊤ D.y₀ aux_sym_9307).2.2.2.2.2.2.2.1
  have ws : D.aux_sym_179 ⊤ D.y₀ = D.X := by
    ext y; simp [AuxStruct54.aux_sym_179, aux_eq_lem_7409]
  rwa [ws] at h

theorem aux_sym_1364 {Γ : Subgroup (aux_sym_5527 D.n)} {k : ℕ} {r : aux_sym_7723 D M w} :
    r ∈ complexDef_360 M w Γ k ↔ ∃ f, complexDef_150 D Γ (w * k) f ∧ r.1 = hat D k f := by
  constructor
  · intro h
    unfold complexDef_360 at h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, aux_lem_17410 Γ _, by funext p; simp [hat]⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, ex⟩ := hx
      obtain ⟨g, hg, aux_sym_5223⟩ := hy
      exact ⟨f + g, of_complex_lem_109 Γ hf hg, by funext p; simp [ex, aux_sym_5223, hat, mul_add]⟩
    | smul c x _ hx =>
      obtain ⟨f, hf, ex⟩ := hx
      exact ⟨c • f, of_complex_lem_741 Γ c hf, by funext p; simp [ex, hat]; try ring⟩
  · intro h; exact Submodule.subset_span h

theorem mem_of_subgroup_lem_13 {Γ : Subgroup (aux_sym_5527 D.n)} {j k : ℕ} {a b : aux_sym_7723 D M w} (ha : a ∈ complexDef_360 M w Γ j)
    (hb : b ∈ complexDef_360 M w Γ k) : a * b ∈ complexDef_360 M w Γ (j + k) := by
  obtain ⟨f, hf, aux_sym_10896⟩ := aux_sym_1364.1 ha
  obtain ⟨g, hg, aux_sym_8738⟩ := aux_sym_1364.1 hb
  refine aux_sym_1364.2 ⟨f * g, by rw [mul_add]; exact of_complex_lem_136 Γ hf hg, ?_⟩
  funext p; simp [aux_sym_10896, aux_sym_8738, hat, pow_add]; try ring

theorem mem_of_subgroup_lem_2 (Γ : Subgroup (aux_sym_5527 D.n)) : (1 : aux_sym_7723 D M w) ∈ complexDef_360 M w Γ 0 :=
  aux_sym_1364.2 ⟨fun _ => 1, by rw [mul_zero]; exact aux_lem_14141 Γ, by funext p; simp [hat]⟩

theorem mem_of_complex_lem_91 {k : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} (hf : D.AuxStruct153 M (w * k) f) : hat D k f ∈ aux_sym_7723 D M w :=
  Algebra.subset_adjoin ⟨k, f, hf, rfl⟩

theorem i_sup_eq_lem_6 : ⨆ k, complexDef_360 M w (D.aux_sym_5807 M) k = ⊤ := by
  have mul : ∀ a b : aux_sym_7723 D M w, a ∈ ⨆ k, complexDef_360 M w (D.aux_sym_5807 M) k → b ∈ ⨆ k, complexDef_360 M w (D.aux_sym_5807 M) k →
      a * b ∈ ⨆ k, complexDef_360 M w (D.aux_sym_5807 M) k := by
    intro a b ha hb
    rw [Submodule.iSup_eq_span] at ha hb ⊢
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
        exact Submodule.subset_span (Set.mem_iUnion.2 ⟨j + k, mem_of_subgroup_lem_13 hj hk⟩)
      | zero => rw [mul_zero]; exact zero_mem _
      | add y y' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | zero => rw [zero_mul]; exact zero_mem _
    | add x x' _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  have key : ∀ (F : D.X × ℂ → ℂ) (hF : F ∈ aux_sym_7723 D M w), (⟨F, hF⟩ : aux_sym_7723 D M w) ∈ ⨆ k, complexDef_360 M w (D.aux_sym_5807 M) k := by
    intro F hF
    unfold aux_sym_7723 at hF
    induction hF using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, f, hf, rfl⟩ := hx
      exact Submodule.mem_iSup_of_mem k (aux_sym_1364.2 ⟨f, hf, rfl⟩)
    | algebraMap c =>
      convert Submodule.smul_mem (⨆ k, complexDef_360 M w (D.aux_sym_5807 M) k) c
        (Submodule.mem_iSup_of_mem 0 (mem_of_subgroup_lem_2 (M := M) (w := w) (D.aux_sym_5807 M))) using 1
      apply Subtype.ext; funext p; simp [Algebra.algebraMap_eq_smul_one]
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul _ _ hx hy
  rw [eq_top_iff]
  rintro ⟨F, hF⟩ -
  exact key F hF

theorem eq_zero_of_subgroup_finset_lem {Γ : Subgroup (aux_sym_5527 D.n)} (s : Finset ℕ) (v : ℕ → aux_sym_7723 D M w) (aux_sym_6589 : ∀ k, v k ∈ complexDef_360 M w Γ k)
    (h0 : ∑ k ∈ s, v k = 0) : ∀ k ∈ s, v k = 0 := by
  choose f hf aux_sym_2110 using fun k => aux_sym_1364.1 (aux_sym_6589 k)
  intro k hk
  apply Subtype.ext
  rw [aux_sym_2110 k, ZeroMemClass.coe_zero]
  funext p
  have hp : ∀ t : ℂ, ∑ j ∈ s, t ^ j * f j p.1 = 0 := fun t => by
    have := congrArg (fun r : aux_sym_7723 D M w => r.1 (p.1, t)) h0
    simpa [aux_sym_2110, hat, Finset.sum_apply] using this
  let P : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (f j p.1) * Polynomial.X ^ j
  have P0 : P = 0 := Polynomial.funext fun t => by
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← hp t]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff k) P0
  simp [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, hk] at hc
  simp [hat, hc]

theorem iff_of_subgroup_lem_13 {Γ : Subgroup (aux_sym_5527 D.n)} (hΓ : Γ ≤ D.aux_sym_5807 3) (k : ℕ) (r : aux_sym_7723 D M w) :
    r ∈ complexDef_360 M w Γ k ↔ complexDef_150 D Γ (w * k) (aux_sym_262 r) ∧ r.1 = hat D k (aux_sym_262 r) := by
  constructor
  · intro h
    obtain ⟨f, hf, e⟩ := aux_sym_1364.1 h
    have aux_sym_7073 : ∀ y ∈ D.X, aux_sym_262 r y = f y := fun y hy => by simp [aux_sym_262, hy, e, hat]
    refine ⟨⟨mem_of_complex_lem_151 hf.1 fun y hy => (aux_sym_7073 y hy).symm, fun γ hγ y hy => ?_⟩, ?_⟩
    · rw [aux_sym_7073 _ (aux_mem_lem_627 (hΓ hγ) hy), aux_sym_7073 y hy, hf.2 γ hγ y hy]
    · rw [e]; funext p; simp [hat, aux_sym_7073 p.1 p.1.2]
  · rintro ⟨h1, h2⟩; exact aux_sym_1364.2 ⟨aux_sym_262 r, h1, h2⟩

end h_step_26467

theorem aux_lem_12336 (h5 : F.aux_sym_3740) : finsetISupSumDef := fun D M w =>
  ⟨aux_lem_9065 (aux_lem_13052 h5 D), fun r => mem_of_complex_lem_30 (of_complex_lem_442 r.2) 1, i_sup_eq_lem_6, fun s v aux_sym_6589 h0 => eq_zero_of_subgroup_finset_lem s v aux_sym_6589 h0,
    fun Γ hΓ k r => iff_of_subgroup_lem_13 hΓ k r⟩

end aux_sym_6671.aux_sym_9728
