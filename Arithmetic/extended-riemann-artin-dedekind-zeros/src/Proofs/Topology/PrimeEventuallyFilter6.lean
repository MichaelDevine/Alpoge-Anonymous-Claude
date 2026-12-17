module

public import Proofs.Polynomial.PolyPrimeFilterLe
public import Proofs.Topology.PrimeFilterNnreal5

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs304
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {α α' : M.F} (h : aux_sym_6440.aux_sym_9799 α α') {ϱ : ℕ}

def finsetDef_242 (ϱ f : ℕ) (x : aux_sym_8690 (AuxNs1460.aux_decl_111 K p) M) (i : ℕ) : ℝ :=
  aux_sym_5571 (fun n => (auxDef_3599 p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (aux_sym_8690.aux_decl_811 (f + i) (0 : K) (auxDef_3599 p h (f + i) 0 ϱ) x)

theorem aux_le_lem_3220 {I : Type} [Fintype I] {e c : aux_sym_10033.AuxNs66 M} {Γ Γ₀ Γ₁ : Set ℝ}
    (C : AuxStruct121 e α α' ϱ Γ I) (h₁ : aux_sym_6440.AuxNs5301 e.z e.z' α) (h₂ : aux_sym_6440.AuxNs5301 e.z e.z' α')
    {f i₀ i i' : ℕ} {τ : ℤ → ℝ} (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1)
    (hc : AuxNs2794 e c fun m => auxDef_3599 p h (f + i) (τ m) ϱ) {X : AuxNs4727 M} (hX : X.AuxNs586)
    (hXe : ∀ u : M.toAuxStruct26.subalgebraDef_25, (∀ S, aux_sym_6440.AuxNs6352 e.z e.z' S → S.linearMapDef_4 u ≤ S) →
      ∀ q, (X.b q).linearMapDef_4 u ≤ X.b q)
    (g₀ : aux_sym_7090 (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, aux_sym_7090 (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : aux_sym_7090 (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ}
    (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀) (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁)
    (b₀ : val (C.E (C.aux_sym_277 Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.aux_sym_277 Γ₁ δ₁)) ≤ β) :
    AuxStruct315.aux_decl_247 (aux_sym_8690.aux_decl_811 (f + i') (0 : K) (auxDef_3599 p h (f + i') 0 ϱ) (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX))
      ((auxDef_3599 p h (f + i') 0 ϱ).aux_decl_958 Unit
        (aux_sym_8690.aux_decl_811 (f + i) (0 : K) c (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (finsetDef_242 h ϱ f (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX) i' -
          finsetDef_242 h ϱ f (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX) i₀) := by
  have hN : (1 : ℝ) ≤ (p : ℝ) ^ f := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
  have hp : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have cast : ∀ n, (p : ℝ) ^ (f + n) = (p : ℝ) ^ f * ((p ^ n : ℕ) : ℝ) := fun n => by
    push_cast; ring
  let x : I → ℤ := fun k => ⌊(p : ℝ) ^ f * C.a k⌋
  let w₀ : I → ℤ := fun k => aux_sym_102 (p ^ i₀) 0 ((p : ℝ) ^ f * C.a k)
  let w : I → ℤ := fun k => aux_sym_102 (p ^ i) (τ (C.m k)) ((p : ℝ) ^ f * C.a k)
  let w' : I → ℤ := fun k => aux_sym_102 (p ^ i') 0 ((p : ℝ) ^ f * C.a k)
  have hx : ∀ k, |x k| ≤ (ϱ * p ^ f : ℕ) := C.aux_le_lem_7356 (p := p) f
  have hY : C.aux_sym_5188 C.m (C.auxDef_5009 x (ϱ * p ^ f) (X.aux_sym_3864 (aux_sym_439 (0 : K)) _)) :=
    AuxStruct177.aux_lem_22199 fun n => of_matrix_lem_143 X (by rw [AuxStruct177.aux_lem_17651, Set.inter_self])
      (fun q => aux_iff_lem_403.2 (hXe _ (C.aux_sym_10934 n) q)) _ _
  have r' := C.aux_lem_16380 h h₁ h₂ f i' g'
  obtain ⟨c₂, hc₂⟩ := C.aux_exists_lem_489 fun k => (p ^ i : ℕ) * x k + w k
  have e₀ := AuxStruct177.aux_lem_10395 p (w := w₀) hx f i₀ hX (fun k => aux_le_lem_10327 (hp i₀) le_rfl _)
    (C.aux_lem_16380 h h₁ h₂ f i₀ (g₀.trans s₀))
  have e' := AuxStruct177.aux_lem_10395 p (w := w') hx f i' hX (fun k => aux_le_lem_10327 (hp i') le_rfl _) r'
  have e₂ := AuxStruct177.aux_lem_10395 p (w := w) hx f i hX (fun k => aux_le_lem_10327 (hp i) (hτ _).1 _) hc₂
  have h_step_36781 := C.aux_lem_24461 (f := fun m k => ⌊(p : ℝ) ^ (f + i) * C.a k + τ m⌋) hc fun k =>
      C.aux_lem_27745 h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  have aux_sym_3679 := C.aux_le_lem_8911 hc₂ h_step_36781 (fun k hk =>
      (C.aux_eq_lem_6638 hN (hp i) (hτ _) ((aux_subset_lem_145 p f i₀).trans g₀) hδ₀ hk).symm.trans
        (by congr 1; rw [cast]; ring)) (X.pull (polyPrimeDef_7 K p i)) (γ := aux_sym_439 (0 : K))
    (by simp [det_eq_lem_43])
  simp only [← aux_lem_19887 p f i hX, e₂] at aux_sym_3679
  have h_step_51419 : ∀ n : ℤ, (auxDef_3599 p h f 0 ϱ).z'.step n = C.E {k | n ≤ (-x) k} := fun n => by
    simpa [x, le_neg (a := n)] using (C.aux_lem_27745 h h₁ h₂ f (θ := 0) ⟨le_rfl, one_pos⟩
      ((aux_subset_lem_145 p f i').trans g')).aux_sym_10834 (-n)
  have core := C.card_le_of_finset_lem_37 (w₀ := w₀) (w := w) (w' := w') hY
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg (x k)).trans_le (hx k))))
    (c' := fun k => (p ^ i' : ℕ) * x k + w' k)
    (fun k l e => by simp only [x] at e ⊢; simp only [e, add_le_add_iff_left])
    (C.aux_le_lem_9952 hN (hp i) (hp i') (θ := τ) (θ' := fun _ => 0) (fun _ => ⟨le_rfl, one_pos⟩)
      (fun k => by rw [← cast]; exact g₁ k) hδ₁)
    (C.aux_le_lem_9952 hN (hp i₀) (hp i) (Γ₀ := Γ₀) (θ := fun _ => 0) (θ' := τ) hτ
      (fun _ => by rw [← cast]; exact g₀) hδ₀)
  have hcard : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) =
      2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1 := by
    rw [Int.card_Icc]; norm_cast; omega
  rw [hcard] at core
  simp only [finsetDef_242, h_step_51419]
  rw [r'.aux_decl_958, e', e₀]
  refine (AuxStruct315.aux_le_lem_7107 _ _ _).trans
    ((add_le_add core ((C.aux_le_lem_3641 _ _ _).trans aux_sym_3679)).trans ?_)
  nlinarith [(by positivity : (0 : ℝ) ≤ (ϱ * p ^ f : ℕ))]

theorem eventually_filter_le_lem_28 (ϱ f : ℕ) {X : AuxNs4727 M} (hX : X.AuxNs586) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : aux_sym_10033.AuxNs66 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toAuxStruct26.subalgebraDef_25, (∀ S, aux_sym_6440.AuxNs6352 e.z e.z' S → S.linearMapDef_4 u ≤ S) →
        ∀ q, (X.b q).linearMapDef_4 u ≤ X.b q) →
      aux_sym_6440.AuxNs5301 e.z e.z' α → aux_sym_6440.AuxNs5301 e.z e.z' α' → AuxNs2794 e c (fun m => auxDef_3599 p h j (τ m) ϱ) →
        ∀ᶠ j' in atTop,
        AuxStruct315.aux_decl_247 (aux_sym_8690.aux_decl_811 j' (0 : K) (auxDef_3599 p h j' 0 ϱ) (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX))
          ((auxDef_3599 p h j' 0 ϱ).aux_decl_958 Unit (aux_sym_8690.aux_decl_811 j (0 : K) c (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX))) ≤
            η := by
  have h_step_21241 : 0 < η / 8 := by positivity
  obtain ⟨i₀, hi₀⟩ := (frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop
    (f := finsetDef_242 h ϱ f (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX)) fun i => by
      unfold finsetDef_242 aux_sym_5571; exact Finset.sum_nonneg fun n _ => aux_sym_7861.aux_sym_10201 _)
    (sub_lt_self _ h_step_21241)).exists
  have ev := eventually_lt_of_limsup_lt (f := atTop) (lt_add_of_pos_right _ h_step_21241)
    (isBoundedUnder_of (u := finsetDef_242 h ϱ f (aux_sym_8690.gen (AuxNs1460.aux_decl_111 K p) f X hX))
      ⟨_, fun i => aux_le_lem_2218 _ _ _⟩)
  obtain ⟨β, hβ, h_step_18296⟩ := exists_pos_mul_lt (half_pos hη) (8 + 16 * (2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1))
  have h_step_6170 := aux_lem_11646 (aux_lt_lem_883 p (f + i₀)) 0 (-(ϱ : ℝ)) (ϱ + 1)
  obtain ⟨δ₀, hδ₀, hb₀⟩ := aux_lem_6134 α α' ϱ h_step_6170 hβ
  obtain ⟨i₁, hi₁⟩ := le_of_prime_lem_72 p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ : ∃ i, j = f + i := ⟨j - f, by omega⟩
  obtain ⟨Γ₁, aux_sym_4056, g₁⟩ : ∃ Γ₁ : Set ℝ, (Γ₁ ∩ Set.Icc (-(ϱ : ℝ)) (ϱ + 1)).Finite ∧
      ∀ m : ℤ, |m| ≤ e.R → aux_sym_7090 ((p : ℝ) ^ (f + i)) (τ m) ⊆ Γ₁ :=
    ⟨⋃ m ∈ Finset.Icc (-(e.R : ℤ)) e.R, aux_sym_7090 ((p : ℝ) ^ (f + i)) (τ m), by
      rw [Set.iUnion₂_inter]
      exact (Finset.finite_toSet _).biUnion fun m _ => aux_lem_11646 (aux_lt_lem_883 p _) _ _ _,
      fun m hm => Set.subset_iUnion₂_of_subset m (Finset.mem_Icc.2 (abs_le.1 hm)) subset_rfl⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := aux_lem_6134 α α' ϱ aux_sym_4056 hβ
  obtain ⟨i₂, hi₂⟩ := le_of_prime_lem_72 p hδ₁
  filter_upwards [eventually_ge_atTop (f + max i₂ i₀), (tendsto_sub_atTop_nat f).eventually ev]
    with j' hj' hu'
  obtain ⟨i', rfl⟩ : ∃ i', j' = f + i' := ⟨j' - f, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hu'
  obtain ⟨I, _, ⟨C⟩⟩ := aux_lem_7012 p h ϱ e h₁ h₂ (Γ := aux_sym_7090 ((p : ℝ) ^ (f + i')) 0 ∪
    aux_sym_7090 ((p : ℝ) ^ (f + i₀)) 0 ∪ Γ₁) (.subset (by
      simp only [Set.union_inter_distrib_right]
      exact ((aux_lem_11646 (aux_lt_lem_883 p _) 0 _ _).union h_step_6170).union aux_sym_4056)
        (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc le_rfl (by linarith))))
  refine (aux_le_lem_3220 h C h₁ h₂ hτ hc hX hXe subset_rfl (fun k => g₁ _ (C.aux_sym_2600 k))
    (fun _ ht => .inl (.inl ht)) (fun _ ht => .inl (.inr ht)) (fun _ ht => .inr ht)
    (hi₁ i (by omega)) (hi₂ i' (by omega)) (hb₀ e _ I C fun _ ht => .inl (.inr ht))
    (hb₁ e _ I C fun _ ht => .inr ht)).trans ?_
  linarith
end aux_sym_4249.aux_sym_1256.AuxNs304
