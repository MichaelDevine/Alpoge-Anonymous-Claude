module

public import Proofs.Submodule.SubmoduleLinearMapPrimeIff2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs304
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {I : Type} [Fintype I]

def aux_sym_7090 (Q θ : ℝ) : Set ℝ := {t | ∃ v : ℤ, Q * t + θ = v}
theorem aux_lem_11646 {Q : ℝ} (hQ : 0 < Q) (θ a b : ℝ) : (aux_sym_7090 Q θ ∩ Set.Icc a b).Finite := by
  refine ((Finset.Icc ⌊Q * a + θ⌋ ⌈Q * b + θ⌉).finite_toSet.image
    fun v : ℤ => ((v : ℝ) - θ) / Q).subset
    fun t ⟨⟨v, aux_sym_6589⟩, ha, hb⟩ => ⟨v, ?_, by rw [div_eq_iff hQ.ne']; linarith⟩
  simp only [Finset.coe_Icc, Set.mem_Icc, Int.floor_le_iff, Int.le_ceil_iff]
  constructor <;> nlinarith

theorem sum_le_of_finset_lem_29 (y : M.F) (G : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∑ t ∈ G, (val (y.step (t - δ)) - val (y.step t)) ≤ η := by
  have lim := tendsto_finsetSum G fun t _ => ((aux_sym_6440.tendsto_nhds_lem_297 y t).comp
    (tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((continuous_sub_left t).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun δ hδ =>
        show t - δ < t by linarith [Set.mem_Ioi.1 hδ]⟩)).sub_const (val (y.step t))
  simp only [sub_self, Finset.sum_const_zero] at lim
  obtain ⟨δ, ⟨h₁, h₂⟩, h₃⟩ :=
    ((eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iic_mem_nhds one_pos))).and
    (lim.eventually (ge_mem_nhds hη))).exists
  exact ⟨δ, h₁, h₂, h₃⟩

theorem AuxStruct177.sum_le_of_finset_lem_63 (F : AuxStruct177 M I) {J : Type} (G : Finset J) (A : J → Set I) :
    val (F.E {k | ∃ t ∈ G, k ∈ A t}) ≤ ∑ t ∈ G, val (F.E (A t)) := by
  classical
  induction G using Finset.induction_on with
  | empty => simp [F.aux_eq_lem_7019, aux_sym_7861.val_bot]
  | insert a s ha ih =>
    have e : {k | ∃ t ∈ insert a s, k ∈ A t} = A a ∪ {k | ∃ t ∈ s, k ∈ A t} := by ext k; simp
    rw [Finset.sum_insert ha, e]
    exact (F.aux_le_lem_7577 _ _).trans (add_le_add le_rfl ih)

def AuxStruct121.aux_sym_277 {e : aux_sym_10033.AuxNs66 M} {α α' : M.F} {ϱ : ℕ} {Γ : Set ℝ} (C : AuxStruct121 e α α' ϱ Γ I)
    (Γ₀ : Set ℝ) (δ : ℝ) : Set I := {k | ∃ t ∈ Γ₀, t - δ ≤ C.a k ∧ C.a k < t}
theorem aux_lem_6134 (α α' : M.F) (ϱ : ℕ) {Γ₀ : Set ℝ}
    (h₀ : (Γ₀ ∩ Set.Icc (-ϱ : ℝ) (ϱ + 1)).Finite) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (e : aux_sym_10033.AuxNs66 M) (Γ : Set ℝ) (I : Type) [Fintype I] (C : AuxStruct121 e α α' ϱ Γ I),
      Γ₀ ⊆ Γ → val (C.E (C.aux_sym_277 Γ₀ δ)) ≤ η := by
  obtain ⟨δ, hδ, hδ₁, hsum⟩ := sum_le_of_finset_lem_29 (α.aux_decl_133 ϱ) h₀.toFinset hη
  refine ⟨δ, hδ, fun e Γ I _ C hΓ => ?_⟩
  refine le_trans (AuxStruct315.aux_sym_5520 (AuxStruct177.aux_le_lem_7464 ?_)) ((C.sum_le_of_finset_lem_63 h₀.toFinset
    fun t => {l | t - δ ≤ C.a l} ∩ {l | t ≤ C.a l}ᶜ).trans
      (le_trans (Finset.sum_le_sum fun t ht => ?_) hsum))
  · rintro k ⟨t, ht, h₁, h₂⟩
    exact ⟨t, h₀.mem_toFinset.2 ⟨ht, by linarith [(C.aux_sym_2764 k).1], by linarith [(C.aux_sym_2764 k).2]⟩,
      h₁, not_le.2 h₂⟩
  rw [C.aux_eq_lem_4862 (A := {l | t - δ ≤ C.a l}) (B := {l | t ≤ C.a l}) fun l (hl : t ≤ C.a l) =>
    show t - δ ≤ C.a l by linarith, C.good t (hΓ (h₀.mem_toFinset.1 ht).1)]
  linarith [AuxStruct315.aux_sym_5520 (C.le (t - δ))]

variable {p : ℕ} [Fact p.Prime] {α α' : M.F} (h : aux_sym_6440.aux_sym_9799 α α')
theorem aux_lt_lem_883 (p : ℕ) [Fact p.Prime] (j : ℕ) : (0 : ℝ) < p ^ j :=
  pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j

theorem aux_eq_lem_12774 (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) (u : ℤ) :
    (auxDef_3599 p h j θ ϱ).z.step u = (α.aux_decl_133 ϱ).step ((u - θ) / p ^ j) := by
  have hp := aux_lt_lem_883 p j
  have e : ⌈(u : ℝ) - θ⌉ = u := Int.ceil_eq_iff.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have key : ∀ m : ℤ, ((u : ℝ) - θ ≤ m ↔ (u : ℝ) ≤ m) := fun m => by
    rw [← Int.ceil_le, e, Int.cast_le]
  have c₁ := key (-(ϱ * p ^ j : ℕ))
  have c₂ := key (ϱ * p ^ j : ℕ)
  push_cast at c₁ c₂
  rw [nnreal_eq_lem_67, aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_3903,
    aux_sym_6440.aux_sym_10291 (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  simp only [zero_add, one_mul, sub_zero, div_one, Int.ceil_intCast, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_mul, Nat.cast_mul, Nat.cast_pow, div_le_iff₀ hp, neg_mul, c₁, c₂]

namespace AuxStruct121
variable {e : aux_sym_10033.AuxNs66 M} {ϱ : ℕ} {Γ : Set ℝ} (C : AuxStruct121 e α α' ϱ Γ I)
theorem aux_lem_27745 (h₁ : aux_sym_6440.AuxNs5301 e.z e.z' α) (h₂ : aux_sym_6440.AuxNs5301 e.z e.z' α') (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : aux_sym_7090 (p ^ j) θ ⊆ Γ) :
    C.aux_sym_96 (auxDef_3599 p h j θ ϱ) fun k => ⌊p ^ j * C.a k + θ⌋ := by
  have hp := aux_lt_lem_883 p j
  refine C.toAuxStruct177.aux_lem_24979 (fun n => ?_) fun b A =>
    C.aux_sym_940 _ (aux_lem_14803 h j θ ϱ e.aux_sym_2786 h₁ h₂).2 (aux_lem_24413 h j θ ϱ).2 b A
  have hs : ((n : ℝ) - θ) / p ^ j ∈ Γ := hΓ ⟨n, by field_simp; ring⟩
  rw [aux_eq_lem_12774 h j hθ ϱ n, ← C.good _ hs]
  congr 1; ext k
  simp only [Set.mem_ofPred_eq, Int.le_floor, div_le_iff₀ hp]
  constructor <;> intro <;> linarith

theorem aux_sym_4773 {S : M.Sub Unit} (hS : aux_sym_6440.AuxNs6352 e.z e.z' S) : C.aux_sym_5188 C.m S :=
  fun n w hw => aux_lem_17461.1 (aux_iff_lem_403.2 (C.aux_sym_10934 n S hS)) w hw

theorem aux_lem_24461 {c : aux_sym_10033.AuxNs66 M} {cs : ℤ → aux_sym_10033.AuxNs66 M} (hc : AuxNs2794 e c cs) {f : ℤ → I → ℤ}
    (hf : ∀ k, C.aux_sym_96 (cs (C.m k)) (f (C.m k))) : C.aux_sym_96 c fun k => f (C.m k) k := fun a => by
  constructor
  · refine C.aux_eq_lem_15842 (C.aux_sym_4773 (hc.aux_sym_10934.1 a)) (A := fun n => {k | a ≤ f n k}) fun k => ?_
    rw [C.aux_sym_9942 k, (hc.eq (C.m k) a).1, ((hf k) a).1]
  · refine C.aux_eq_lem_15842 (C.aux_sym_4773 (hc.aux_sym_10934.2 a)) (A := fun n => {k | a ≤ -f n k}) fun k => ?_
    rw [C.aux_sym_9942 k, (hc.eq (C.m k) a).2, ((hf k) a).2]

end AuxStruct121

def aux_sym_102 (r : ℕ) (θ b : ℝ) : ℤ := min ⌊r * Int.fract b + θ⌋ (r - 1)
theorem aux_eq_lem_7085 (r : ℕ) (θ b : ℝ) : ⌊r * b + θ⌋ = r * ⌊b⌋ + ⌊r * Int.fract b + θ⌋ := by
  have e : (r : ℝ) * b + θ = ((r * ⌊b⌋ : ℤ) : ℝ) + (r * Int.fract b + θ) := by
    rw [← Int.self_sub_floor]; push_cast; ring
  rw [e, Int.floor_intCast_add]

theorem aux_le_lem_10327 {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ θ) (b : ℝ) :
    0 ≤ aux_sym_102 r θ b ∧ aux_sym_102 r θ b < r := by
  have := Int.floor_nonneg.2 (add_nonneg (mul_nonneg r.cast_nonneg (Int.fract_nonneg b)) hθ)
  unfold aux_sym_102; omega

theorem aux_eq_lem_9968 {r : ℕ} {θ b : ℝ} (h : r * Int.fract b + θ < r) :
    ⌊r * b + θ⌋ = r * ⌊b⌋ + aux_sym_102 r θ b := by
  rw [aux_eq_lem_7085, aux_sym_102,
    min_eq_left (Int.le_sub_one_of_lt (Int.floor_lt.2 (by exact_mod_cast h)))]

theorem aux_eq_lem_3289 {r : ℕ} (hr : 0 < r) (b : ℝ) : ⌊r * b + 0⌋ = r * ⌊b⌋ + aux_sym_102 r 0 b :=
  aux_eq_lem_9968 (by simpa using mul_lt_of_lt_one_right (Nat.cast_pos.2 hr) (Int.fract_lt_one b))

theorem aux_le_lem_4903 {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (h : aux_sym_102 r θ b < aux_sym_102 r θ b') :
    ∃ s, Int.fract b < s ∧ s ≤ Int.fract b' ∧ ∃ v : ℤ, r * s + θ = v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : aux_sym_102 r θ b = ⌊(r : ℝ) * Int.fract b + θ⌋ := by
    have := min_le_right ⌊(r : ℝ) * Int.fract b' + θ⌋ (r - 1); unfold aux_sym_102 at *; omega
  have h₂ : ((aux_sym_102 r θ b + 1 : ℤ) : ℝ) ≤ r * Int.fract b' + θ :=
    (Int.cast_le.2 (h.trans_le (min_le_left _ _))).trans (Int.floor_le _)
  refine ⟨(aux_sym_102 r θ b + 1 - θ) / r, ?_, ?_, aux_sym_102 r θ b + 1, ?_⟩
  · rw [lt_div_iff₀ hr', h₁]; linarith [Int.lt_floor_add_one ((r : ℝ) * Int.fract b + θ)]
  · rw [div_le_iff₀ hr']; push_cast at h₂; linarith
  · field_simp; push_cast; ring

theorem aux_le_lem_1730 {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : aux_sym_102 r θ b' ≤ aux_sym_102 r θ b) : Int.fract b' - 2 / r ≤ Int.fract b := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : (aux_sym_102 r θ b : ℝ) ≤ r * Int.fract b + θ :=
    (Int.cast_le.2 (min_le_left _ _)).trans (Int.floor_le _)
  have h₂ : (r : ℝ) * Int.fract b' + θ - 2 < aux_sym_102 r θ b' := by
    rcases min_cases ⌊(r : ℝ) * Int.fract b' + θ⌋ ((r : ℤ) - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [aux_sym_102, e]
    · linarith [Int.sub_one_lt_floor ((r : ℝ) * Int.fract b' + θ)]
    · push_cast; linarith [mul_lt_mul_of_pos_left (Int.fract_lt_one b') hr', hθ.2]
  refine le_of_mul_le_mul_left ?_ hr'
  rw [mul_sub, mul_div_cancel₀ _ hr'.ne']
  linarith [(Int.cast_le (R := ℝ)).2 h]

namespace AuxStruct121
variable {e : aux_sym_10033.AuxNs66 M} {ϱ : ℕ} {Γ Γ₀ : Set ℝ} (C : AuxStruct121 e α α' ϱ Γ I) {N : ℝ} {δ : ℝ}
theorem aux_mem_lem_293 (hN : 1 ≤ N) (hδ : 0 ≤ δ) {k : I} {s : ℝ} (h₁ : Int.fract (N * C.a k) < s)
    (h₂ : s - δ ≤ Int.fract (N * C.a k)) (h₃ : (⌊N * C.a k⌋ + s) / N ∈ Γ₀) : k ∈ C.aux_sym_277 Γ₀ δ := by
  have hN₀ : (0 : ℝ) < N := by linarith
  have e := Int.floor_add_fract (N * C.a k)
  refine ⟨_, h₃, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ hN₀]
    nlinarith [mul_nonneg hδ (sub_nonneg.2 hN)]
  · rw [lt_div_iff₀ hN₀]; linarith

theorem aux_le_lem_9952 (hN : 1 ≤ N) {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') {θ θ' : ℤ → ℝ}
    (h_step_23956 : ∀ m, θ' m ∈ Set.Ico (0 : ℝ) 1) (hΓ : ∀ k, aux_sym_7090 (N * r) (θ (C.m k)) ⊆ Γ₀)
    (hδ : 2 / (r' : ℝ) ≤ δ) :
    ∀ k ∉ C.aux_sym_277 Γ₀ δ, ∀ l, C.m l = C.m k →
      aux_sym_102 r' (θ' (C.m l)) (N * C.a l) ≤ aux_sym_102 r' (θ' (C.m k)) (N * C.a k) →
      aux_sym_102 r (θ (C.m l)) (N * C.a l) ≤ aux_sym_102 r (θ (C.m k)) (N * C.a k) := by
  intro k hk l hl h'
  rw [hl] at h' ⊢
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨s, hs₁, hs₂, v, aux_sym_6589⟩ := aux_le_lem_4903 hr hlt
  have hN₀ : N ≠ 0 := by linarith
  refine hk (C.aux_mem_lem_293 hN (le_trans (by positivity) hδ) hs₁
    (by linarith [aux_le_lem_1730 hr' (h_step_23956 (C.m k)) h']) (hΓ k ⟨r * ⌊N * C.a k⌋ + v, ?_⟩))
  push_cast; rw [← aux_sym_6589]; field_simp; ring

theorem aux_eq_lem_6638 (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hΓ : aux_sym_7090 N 0 ⊆ Γ₀) (hδ : 2 / (r : ℝ) ≤ δ) {k : I} (hk : k ∉ C.aux_sym_277 Γ₀ δ) :
    ⌊r * (N * C.a k) + θ⌋ = r * ⌊N * C.a k⌋ + aux_sym_102 r θ (N * C.a k) := by
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hN₀ : N ≠ 0 := by linarith
  refine aux_eq_lem_9968 (not_le.1 fun h' => hk (C.aux_mem_lem_293 hN (le_trans (by positivity) hδ)
    (Int.fract_lt_one _) ?_ (hΓ ⟨⌊N * C.a k⌋ + 1, ?_⟩)))
  · nlinarith [hθ.2, mul_div_cancel₀ (2 : ℝ) hr₀.ne']
  · push_cast; field_simp; ring

theorem aux_le_lem_7356 (f : ℕ) (k : I) : |⌊(p : ℝ) ^ f * C.a k⌋| ≤ (ϱ * p ^ f : ℕ) := by
  obtain ⟨m₁, m₂⟩ := C.aux_sym_2764 k; have hp := aux_lt_lem_883 p f
  refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩ <;> push_cast <;> nlinarith

theorem aux_lem_16380 (h₁ : aux_sym_6440.AuxNs5301 e.z e.z' α) (h₂ : aux_sym_6440.AuxNs5301 e.z e.z' α') (f i : ℕ)
    (hΓ : aux_sym_7090 (p ^ (f + i)) 0 ⊆ Γ) : C.aux_sym_96 (auxDef_3599 p h (f + i) 0 ϱ) fun k =>
      (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + aux_sym_102 (p ^ i) 0 (p ^ f * C.a k) := by
  convert C.aux_lem_27745 h h₁ h₂ (f + i) (Set.left_mem_Ico.2 (one_pos (α := ℝ))) hΓ using 2 with k
  rw [← aux_eq_lem_3289 (pow_pos (Fact.out : p.Prime).pos i)]; push_cast; ring_nf

end AuxStruct121
theorem le_of_prime_lem_72 (p : ℕ) [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ) :
    ∃ i₀, ∀ i ≥ i₀, 2 / ((p ^ i : ℕ) : ℝ) ≤ δ := by
  obtain ⟨i₀, hi₀⟩ := exists_nat_ge (2 / δ)
  refine ⟨i₀, fun i hi => ?_⟩
  have : (i₀ : ℝ) < (p ^ i : ℕ) := by
    exact_mod_cast hi.trans_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  rw [div_le_iff₀ hδ] at hi₀
  rw [div_le_iff₀ (by linarith [i₀.cast_nonneg (α := ℝ)])]; nlinarith

theorem aux_subset_lem_145 (p f i : ℕ) : aux_sym_7090 (p ^ f) 0 ⊆ aux_sym_7090 (p ^ (f + i)) 0 := by
  rintro t ⟨v, aux_sym_6589⟩
  exact ⟨p ^ i * v, by push_cast; rw [← aux_sym_6589, pow_add]; ring⟩

end aux_sym_4249.aux_sym_1256.AuxNs304
