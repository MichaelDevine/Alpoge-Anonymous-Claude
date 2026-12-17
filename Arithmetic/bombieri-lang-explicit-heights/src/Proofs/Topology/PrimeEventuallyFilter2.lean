module

public import Proofs.Polynomial.PolyDetPrimeLe
public import Proofs.Topology.PrimeTendstoNhds2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs304
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {α α' : M.F} (h : aux_sym_6440.aux_sym_9799 α α') {ϱ : ℕ}

def finsetDef_242 (ϱ f : ℕ) (x : aux_sym_8690 (AuxNs1460.aux_decl_111 K p) M) (i : ℕ) : ℝ :=
  aux_sym_5571 (fun n => (auxDef_3599 p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (aux_sym_8690.aux_decl_811 (f + i) (0 : K) (auxDef_3599 p h (f + i) 0 ϱ) x)

theorem aux_le_lem_3220 {I : Type} [Fintype I] {e c : aux_sym_10033.AuxNs66 M} {Γ Γ₀ Γ₁ : Set ℝ} (C : AuxStruct121 e α α' ϱ Γ I)
    (h₁ : aux_sym_6440.AuxNs5301 e.z e.z' α) (h₂ : aux_sym_6440.AuxNs5301 e.z e.z' α') {f i₀ i i' : ℕ} {τ : ℤ → ℝ}
    (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) (hc : AuxNs2794 e c fun m => auxDef_3599 p h (f + i) (τ m) ϱ) {X : AuxNs4727 M}
    (hX : X.AuxNs586) (hXe : ∀ u : M.toAuxStruct26.subalgebraDef_25, (∀ S, aux_sym_6440.AuxNs6352 e.z e.z' S → S.linearMapDef_4 u ≤ S) →
      ∀ q, (X.b q).linearMapDef_4 u ≤ X.b q)
    (g₀ : aux_sym_7090 (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, aux_sym_7090 (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : aux_sym_7090 (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ} (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀)
    (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁) (b₀ : val (C.E (C.aux_sym_277 Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.aux_sym_277 Γ₁ δ₁)) ≤ β) :
    AuxStruct315.aux_decl_247 (aux_sym_8690.aux_decl_811 (f + i') (0 : K) (auxDef_3599 p h (f + i') 0 ϱ) (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX))
      ((auxDef_3599 p h (f + i') 0 ϱ).aux_decl_958 Unit (aux_sym_8690.aux_decl_811 (f + i) (0 : K) c (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (finsetDef_242 h ϱ f (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX) i' - finsetDef_242 h ϱ f (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX) i₀) := by
  have pos : ∀ n, 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos
  have hN : (1 : ℝ) ≤ p ^ f := by exact_mod_cast pos f
  have zero : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have aux_sym_4045 := (aux_subset_lem_145 p f i₀).trans g₀
  have hx := C.aux_le_lem_7356 (p := p) f
  have aux_sym_4390 := C.aux_lem_16380 h h₁ h₂ f i₀ (g₀.trans s₀)
  have aux_sym_2317 := C.aux_lem_16380 h h₁ h₂ f i' g'
  have h_step_2488 := C.aux_lem_27745 h h₁ h₂ f zero (aux_sym_4045.trans s₀)
  have rep := C.aux_lem_24461 hc (f := fun m k => ⌊p ^ (f + i) * C.a k + τ m⌋) fun k =>
    C.aux_lem_27745 h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  obtain ⟨d, h_step_42249⟩ := C.aux_exists_lem_489 fun k =>
    (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + aux_sym_102 (p ^ i) (τ (C.m k)) (p ^ f * C.a k)
  have aux_sym_3679 : AuxStruct315.aux_decl_247 (aux_sym_8690.aux_decl_811 (f + i) (0 : K) d (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX))
      (aux_sym_8690.aux_decl_811 (f + i) (0 : K) c (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX)) ≤ 4 * val (C.E (C.aux_sym_277 Γ₀ δ₀)) := by
    rw [aux_lem_19887, aux_lem_19887]
    refine C.aux_le_lem_8911 h_step_42249 rep (fun k hk => ?_) _ (by rw [det_eq_lem_43]; exact one_ne_zero)
    rw [← C.aux_eq_lem_6638 hN (pos i) (hτ _) aux_sym_4045 hδ₀ hk]
    congr 1
    push_cast; ring
  have aux_sym_4773 : C.aux_sym_5188 C.m (C.auxDef_5009 (fun k => ⌊(p : ℝ) ^ f * C.a k⌋) (ϱ * p ^ f) (X.aux_sym_3864 (aux_sym_439 (0 : K)) _)) :=
    AuxStruct177.aux_lem_22199 fun m => of_matrix_lem_143 X (by rw [C.aux_lem_17651, Set.inter_self])
      (fun q => aux_iff_lem_403.2 (hXe _ (C.aux_sym_10934 m) q)) _ _
  have core := C.card_le_of_finset_lem_37 (x := fun k => ⌊(p : ℝ) ^ f * C.a k⌋) aux_sym_4773
    (s := Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (c' := fun k => (p ^ i' : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + aux_sym_102 (p ^ i') 0 (p ^ f * C.a k))
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg _).trans_le (hx k))))
    (fun k l e => by simp only [e, add_le_add_iff_left])
    (C.aux_le_lem_9952 hN (pos i) (pos i') (θ := τ) (θ' := fun _ => 0) (fun _ => zero)
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₁ k) hδ₁)
    (C.aux_le_lem_9952 hN (pos i₀) (pos i) (θ := fun _ => 0) hτ
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₀) hδ₀)
  have steps : (fun n : ℤ => (auxDef_3599 p h f 0 ϱ).z'.step n) =
      fun n => C.E {k | n ≤ (-fun k => ⌊(p : ℝ) ^ f * C.a k⌋) k} := funext fun n => by
    simp only [(h_step_2488 n).2, add_zero, Pi.neg_apply, ← Int.cast_neg, Int.cast_le]
  rw [← AuxStruct177.aux_lem_10395 p hx f i₀ hX (fun k => aux_le_lem_10327 (pos _) le_rfl _) aux_sym_4390,
    ← AuxStruct177.aux_lem_10395 p hx f i' hX (fun k => aux_le_lem_10327 (pos _) le_rfl _) aux_sym_2317,
    ← AuxStruct177.aux_lem_10395 p hx f i hX (fun k => aux_le_lem_10327 (pos _) (hτ _).1 _) h_step_42249, ← steps] at core
  have card : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) = 2 * (ϱ * p ^ f : ℕ) + 1 := by
    rw [Int.card_Icc, show ((ϱ * p ^ f : ℕ) : ℤ) + 1 - -(ϱ * p ^ f : ℕ) = (2 * (ϱ * p ^ f) + 1 : ℕ) by push_cast; ring,
      Int.toNat_natCast]
    push_cast; ring
  rw [card] at core
  rw [aux_sym_2317.aux_decl_958, finsetDef_242, finsetDef_242]
  have L : (0 : ℝ) ≤ 2 * (ϱ * p ^ f : ℕ) + 1 := by positivity
  refine (AuxStruct315.aux_le_lem_7107 _ _ _).trans ((add_le_add core ((C.aux_le_lem_3641 _ _ _).trans aux_sym_3679)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left b₀ L, mul_le_mul_of_nonneg_left b₁ L]

theorem eventually_filter_le_lem_28 (ϱ f : ℕ) {X : AuxNs4727 M} (hX : X.AuxNs586) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : aux_sym_10033.AuxNs66 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toAuxStruct26.subalgebraDef_25, (∀ S, aux_sym_6440.AuxNs6352 e.z e.z' S → S.linearMapDef_4 u ≤ S) → ∀ q, (X.b q).linearMapDef_4 u ≤ X.b q) →
      aux_sym_6440.AuxNs5301 e.z e.z' α → aux_sym_6440.AuxNs5301 e.z e.z' α' → AuxNs2794 e c (fun m => auxDef_3599 p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        AuxStruct315.aux_decl_247 (aux_sym_8690.aux_decl_811 j' (0 : K) (auxDef_3599 p h j' 0 ϱ) (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX))
          ((auxDef_3599 p h j' 0 ϱ).aux_decl_958 Unit (aux_sym_8690.aux_decl_811 j (0 : K) c (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX))) ≤ η := by
  have bdd : BddAbove (Set.range (finsetDef_242 h ϱ f (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX))) :=
    ⟨_, Set.forall_mem_range.2 fun _ => aux_le_lem_2218 _ _ _⟩
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, finsetDef_242 h ϱ f (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX) i)
    (show 0 < η / 4 by positivity))
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1) := ⟨_, rfl⟩
  have hL' : 0 < L := by rw [hL]; positivity
  have hβ : 0 < η / 2 / L := by positivity
  obtain ⟨δ₀, hδ₀, b₀⟩ := aux_lem_6134 α α' ϱ (aux_lem_11646 (aux_lt_lem_883 p (f + i₀)) 0 _ _) hβ
  obtain ⟨i₁, hi₁⟩ := le_of_prime_lem_72 p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj)
  have fin : ∀ a b, ((⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, aux_sym_7090 (p ^ (f + i)) (τ m)) ∩ Set.Icc a b).Finite := fun a b => by
    rw [Set.iUnion₂_inter]
    exact (Set.finite_Icc _ _).biUnion fun m _ => aux_lem_11646 (aux_lt_lem_883 p _) _ _ _
  obtain ⟨δ₁, hδ₁, b₁⟩ := aux_lem_6134 α α' ϱ (fin _ _) hβ
  obtain ⟨i₂, hi₂⟩ := le_of_prime_lem_72 p hδ₁
  filter_upwards [eventually_ge_atTop (f + i₂)] with j' hj'
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj')
  obtain ⟨I, _, ⟨C⟩⟩ := aux_lem_7012 p h ϱ e h₁ h₂ (Γ := aux_sym_7090 (p ^ (f + i')) 0 ∪ (aux_sym_7090 (p ^ (f + i₀)) 0 ∪
    ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, aux_sym_7090 (p ^ (f + i)) (τ m))) (by
      rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right]
      exact (aux_lem_11646 (aux_lt_lem_883 p _) _ _ _).union ((aux_lem_11646 (aux_lt_lem_883 p _) _ _ _).union (fin _ _)))
  have s₀ := (Set.subset_union_left (s := aux_sym_7090 (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := aux_sym_7090 (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, aux_sym_7090 (p ^ (f + i)) (τ m)))
  have s₁ := (Set.subset_union_right (s := aux_sym_7090 (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := aux_sym_7090 (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, aux_sym_7090 (p ^ (f + i)) (τ m)))
  refine (aux_le_lem_3220 h C h₁ h₂ hτ hc hX hXe subset_rfl
    (fun k => Set.subset_biUnion_of_mem (u := fun m => aux_sym_7090 (p ^ (f + i)) (τ m)) (abs_le.1 (C.aux_sym_2600 k)))
    Set.subset_union_left s₀ s₁ (hi₁ i (by omega)) (hi₂ i' (by omega)) (b₀ _ _ _ C s₀) (b₁ _ _ _ C s₁)).trans ?_
  rw [← hL, mul_div_cancel₀ _ hL'.ne']
  linarith [le_ciSup bdd i']
end aux_sym_4249.aux_sym_1256.AuxNs304
