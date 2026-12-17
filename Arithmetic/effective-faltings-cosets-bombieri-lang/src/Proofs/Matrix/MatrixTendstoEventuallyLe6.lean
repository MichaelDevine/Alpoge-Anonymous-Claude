module

public import Proofs.Polynomial.PolyMatrixEuclideanEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.MatrixTendstoNs
variable {S C R ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {𝒜 : S → Type}
  [∀ σ, Fintype (𝒜 σ)] (F : Flat) {𝒰 : Filter S} {s : ℝ}

omit [∀ σ, Fintype (𝒜 σ)] in
theorem aux_lem_8918 {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} (hu : AuxNs641 𝒰 u) (c : ι → C) :
    ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧ ∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ := by
  have h0 (σ i) : 0 ≤ (u (c i) σ).aux_sym_6549 := Real.iSup_nonneg fun _ => norm_nonneg _
  refine ⟨fun σ => ∑ i, (u (c i) σ).aux_sym_6549, by simpa using tendsto_finsetSum univ fun i _ => hu (c i),
    fun σ => sum_nonneg fun i _ => h0 σ i, fun σ i l => ?_⟩
  exact (le_ciSup (f := fun l => ‖(u (c i) σ).d l‖) (Finite.bddAbove_range _) l).trans
    (single_le_sum (fun i _ => h0 σ i) (mem_univ i))

omit [∀ σ, Fintype (𝒜 σ)] in
theorem tendsto_nhds_le_lem_21 {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} {t : R → ∀ σ, aux_sym_340 (𝒜 σ)} (hu : AuxNs641 𝒰 u) (ht : AuxNs641 𝒰 t)
    (c : ι → C) (r : κ → R) : ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧
      (∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ) ∧ ∀ σ k l, ‖(t (r k) σ).d l‖ ≤ ρ σ := by
  obtain ⟨ρ, h, h0, hρ⟩ := aux_lem_8918 hu c
  obtain ⟨ρ', h', h_step_51736, h_step_39170⟩ := aux_lem_8918 ht r
  exact ⟨fun σ => ρ σ + ρ' σ, by simpa using h.add h', fun σ => add_nonneg (h0 σ) (h_step_51736 σ),
    fun σ i l => (hρ σ i l).trans (le_add_of_nonneg_right (h_step_51736 σ)),
    fun σ k l => (h_step_39170 σ k l).trans (le_add_of_nonneg_left (h0 σ))⟩

theorem tendsto_nhds_lem_161 {f ρ : S → ℝ} {x : ℝ} (hf : Tendsto f 𝒰 (𝓝 x)) (h : Tendsto ρ 𝒰 (𝓝 0)) (c : ℝ) :
    Tendsto (fun σ => f σ * Real.exp (Real.pi * ρ σ * c / s)) 𝒰 (𝓝 x) := by
  simpa using hf.mul (((h.const_mul Real.pi).mul_const c).div_const s).rexp

theorem tendsto_nhds_lem_149 (hs : 0 < s) {P : S → aux_sym_10314} {x : ℝ} (hP : Tendsto (fun σ => (P σ).ex F s) 𝒰 (𝓝 x))
    {ρ : S → ℝ} (h : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ) :
    Tendsto (fun σ => (P σ).ex F (s + 4 * ρ σ)) 𝒰 (𝓝 x) := by
  have hG : Tendsto (fun σ => s / (s + 4 * ρ σ)) 𝒰 (𝓝 1) := by
    simpa [hs.ne', Pi.div_def] using
      (tendsto_const_nhds (x := s)).div ((h.const_mul 4).const_add s) (by simpa using hs.ne')
  have := hP.rpow hG (Or.inr one_pos)
  rw [Real.rpow_one] at this
  exact this.congr fun σ => (aux_sym_10314.aux_eq_lem_2041 F hs (by linarith [h0 σ]) _).symm

variable (s) (u : C → ∀ σ, aux_sym_340 (𝒜 σ)) (t : R → ∀ σ, aux_sym_340 (𝒜 σ))

def aux_sym_8607 (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (σ : S) : aux_sym_10314 :=
  aux_sym_5631 s (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h)) m

variable (𝒰) in
def AuxNs6770 (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (x : ℝ) : Prop :=
  Tendsto (fun σ => (aux_sym_8607 s u t b a m σ).ex F s) 𝒰 (𝓝 x)

variable {F s u t} {b : κ → Tag R} {a : ι → Tag C} {m m' : Matrix κ ι ℚ} {x y z : ℝ}

theorem eventually_le_of_matrix_lem (hs : 0 < s) (hu : AuxNs641 𝒰 u) (ht : AuxNs641 𝒰 t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in 𝒰, (aux_sym_352 s (t r σ) (u c σ)).ex F s ≤ B) (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) : ∃ B : ℝ, ∀ᶠ σ in 𝒰, |(aux_sym_8607 s u t b a m σ).ex F s| ≤ B := by
  choose B hB using hb
  obtain ⟨ρ, h, h0, hρ, h_step_39170⟩ := tendsto_nhds_le_lem_21 hu ht (fun i => (a i).c) fun k => (b k).c
  have h2 : 0 < 2 * s := by linarith
  refine ⟨(∑ k, ∑ i, Real.exp ((-(s * (b k).h) + s * (a i).h) / (2 * s)) * B (a i).c (b k).c ^ (s / (2 * s))) ^
    (2 * s / s), ?_⟩
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < s / 4 by linarith),
    eventually_all.2 fun k => eventually_all.2 fun i => hB (a i).c (b k).c] with σ hσ hσ'
  have hle := sum_le_of_matrix_norm_lem_2 F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
    (fun i => (u (a i).c σ).up (s * (a i).h)) hs.le m (h0 σ) (h_step_39170 σ) (hρ σ) (by linarith) h2
  rw [abs_of_nonneg (aux_sym_10314.aux_le_lem_863 ..), aux_sym_10314.aux_eq_lem_2041 F h2 hs]
  refine Real.rpow_le_rpow (aux_sym_10314.aux_le_lem_863 ..) (hle.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_))
    (div_pos h2 hs).le
  rw [exp_eq_lem_113, aux_sym_10314.aux_eq_lem_2041 F hs h2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (aux_sym_10314.aux_le_lem_863 ..) (hσ' k i) (div_pos hs h2).le)
    (Real.exp_pos _).le

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem aux_lem_10852 (e : C → ∀ σ, aux_sym_340 (𝒜 σ)) (σ : S) {c c' : C} (h : c = c') {x x' : ℝ} (hx : x ≤ x') :
    ((e c σ).up x).aux_sym_7606 ((e c' σ).up x') :=
  h ▸ ((aux_sym_340.Loc.aux_sym_169 _).up hx).aux_sym_4418 (aux_sym_340.AuxStruct3.aux_sym_169 (e c σ))

variable [𝒰.NeBot]

theorem AuxNs6770.aux_sym_139 (hs : 0 < s) (hu : AuxNs641 𝒰 u) {a' : ι' → Tag C} {q : Matrix ι ι' ℚ}
    (hq : ∀ i i', q i i' ≠ 0 → a' i' ≤ a i) (h : AuxNs6770 F 𝒰 s u t b a m x) (h' : AuxNs6770 F 𝒰 s u t b a' (m * q) y) :
    y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := aux_lem_8918 hu fun i => (a i).c
  exact le_of_tendsto_of_tendsto' h' (tendsto_nhds_lem_161 h hρ _) fun σ => exp_log_le_of_matrix_lem_2 F _ _ _ m q
    (fun i i' e => aux_lem_10852 u σ (hq i i' e).1 (mul_le_mul_of_nonneg_left (hq i i' e).2 hs.le)) (h0 σ) (hd σ) hs

theorem AuxNs6770.row (hs : 0 < s) (ht : AuxNs641 𝒰 t) {b' : κ' → Tag R} {p : Matrix κ' κ ℚ}
    (hp : ∀ k' k, p k' k ≠ 0 → b k ≤ b' k') (h : AuxNs6770 F 𝒰 s u t b a m x) (h' : AuxNs6770 F 𝒰 s u t b' a (p * m) y) :
    y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := aux_lem_8918 ht fun k => (b k).c
  exact le_of_tendsto_of_tendsto' h' (tendsto_nhds_lem_161 h hρ _) fun σ => exp_log_le_of_matrix_lem_8 F _ _ _ m p
    (fun k' k e => aux_lem_10852 t σ (hp k' k e).1.symm (neg_le_neg (mul_le_mul_of_nonneg_left (hp k' k e).2 hs.le)))
    (h0 σ) (hd σ) hs

theorem AuxNs6770.add (hs : 0 < s) (hu : AuxNs641 𝒰 u) (ht : AuxNs641 𝒰 t) (h : AuxNs6770 F 𝒰 s u t b a m x)
    (h' : AuxNs6770 F 𝒰 s u t b a m' y) (h'' : AuxNs6770 F 𝒰 s u t b a (m + m') z) : z ≤ x + y := by
  obtain ⟨ρ, hρ, h0, hd, hd'⟩ := tendsto_nhds_le_lem_21 hu ht (fun i => (a i).c) fun k => (b k).c
  refine le_of_tendsto_of_tendsto' (tendsto_nhds_lem_149 F hs h'' hρ h0)
    ((tendsto_nhds_lem_149 F hs h hρ h0).add (tendsto_nhds_lem_149 F hs h' hρ h0)) fun σ => ?_
  have := sum_le_of_matrix_norm_lem F (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h))
    hs.le (fun j : Bool => cond j m m') (h0 σ) (hd' σ) (hd σ) le_rfl (by linarith [h0 σ])
  rwa [Fintype.sum_bool, Fintype.sum_bool] at this

theorem AuxNs6770.aux_decl_49 (hs : 0 < s) (ρ : κ → Bool) (γ : ι → Bool) (hm : ∀ k i, m k i ≠ 0 → ρ k = γ i)
    (h : AuxNs6770 F 𝒰 s u t b a (fun k i => if ρ k = true then m k i else 0) x)
    (h' : AuxNs6770 F 𝒰 s u t b a (fun k i => if ρ k = false then m k i else 0) y) (h'' : AuxNs6770 F 𝒰 s u t b a m z) :
    x + y ≤ z := by
  refine le_of_tendsto_of_tendsto' (Tendsto.add h h') h'' fun σ => ?_
  have := sum_le_of_matrix_lem_32 F (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h))
    m ρ γ hm hs
  rwa [Fintype.sum_bool] at this

theorem AuxNs6770.aux_decl_237 (hs : 0 < s) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (hm : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (h : AuxNs6770 F 𝒰 s u t b a (fun k i => if ρ k + γ i = e then m k i else 0) x) (h' : AuxNs6770 F 𝒰 s u t b a m y) :
    x ≤ y :=
  le_of_tendsto_of_tendsto' h h' fun _ => le_of_matrix_lem_166 F _ _ m ρ γ e hm hs

theorem AuxNs6770.shift (hs : 0 < s) (c d : ℝ) (h : AuxNs6770 F 𝒰 s u t b a m x)
    (h' : AuxNs6770 F 𝒰 s u t (Tag.up d ∘ b) (Tag.up c ∘ a) m y) : y = Real.exp (c - d) * x := by
  refine tendsto_nhds_unique h' ((h.const_mul _).congr fun σ => ?_)
  have e : (-(s * d) + s * c) / s = c - d := by field_simp; ring
  rw [aux_sym_8607, ← e, ← exp_of_matrix_lem]
  simp only [aux_sym_8607, aux_sym_340.up, Function.comp, Tag.up, mul_add, neg_add, add_assoc]

open Classical in
private def aux_sym_10991 (f : ι → ι') : Matrix ι ι' ℚ := fun i i' => if f i = i' then 1 else 0

omit [Fintype ι] [Fintype ι'] in
private theorem aux_eq_lem_16639 {f : ι → ι'} {i i'} (h : aux_sym_10991 f i i' ≠ 0) : f i = i' := not_not.1 fun e => h (ite_eq_right e)

theorem aux_exists_lem_450 (hs : 0 < s) (hu : AuxNs641 𝒰 u) (ht : AuxNs641 𝒰 t)
    (N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → Tag R) → (ι → Tag C) → Matrix κ ι ℚ → ℝ≥0)
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      AuxNs6770 F 𝒰 s u t b a m (N b a m)) : ∃ r : aux_sym_9784 C R, AuxNs1708 F 𝒰 s u t r ∧ r.AuxNs4561 := by
  have sub {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ' → Tag R) (a : ι' → Tag C)
      (m : Matrix κ' ι' ℚ) (f : κ → κ') (e : ι → ι') : (N (b ∘ f) (a ∘ e) (m.submatrix f e) : ℝ) ≤ N b a m := by
    have h : m.submatrix f e = aux_sym_10991 f * m * (aux_sym_10991 e).transpose := by
      classical
      ext k i
      simp [Matrix.mul_apply, aux_sym_10991]
    rw [h]
    exact (AuxNs6770.aux_sym_139 hs hu (fun _ _ h => (congrArg a (aux_eq_lem_16639 h)).le) (hN ..) (hN ..)).trans
      (AuxNs6770.row hs ht (fun _ _ h => (congrArg b (aux_eq_lem_16639 h)).ge) (hN ..) (hN ..))
  have ext {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ' → Tag R) (a : ι' → Tag C)
      (m : Matrix κ ι ℚ) (f : κ → κ') (e : ι → ι') :
      (N b a ((aux_sym_10991 f).transpose * m * aux_sym_10991 e) : ℝ) ≤ N (b ∘ f) (a ∘ e) m :=
    (AuxNs6770.aux_sym_139 hs hu (fun _ _ h => (congrArg a (aux_eq_lem_16639 h)).ge) (hN ..) (hN ..)).trans
      (AuxNs6770.row hs ht (fun _ _ h => (congrArg b (aux_eq_lem_16639 h)).le) (hN ..) (hN ..))
  refine ⟨⟨N, fun b a => ?_, fun b a a' m q h => AuxNs6770.aux_sym_139 hs hu h (hN ..) (hN ..),
    fun b b' a m p h => AuxNs6770.row hs ht h (hN ..) (hN ..), @fun ι ι' κ κ' _ _ _ _ b b' a a' m m' w => ?_⟩, hN,
    fun b a m c => ?_, fun b a m c => ?_⟩
  · exact NNReal.coe_injective (tendsto_nhds_unique (hN b a 0)
      (tendsto_const_nhds.congr fun _ => (aux_eq_zero_lem_2110 F _ _).symm))
  · have lower : (N b a m : ℝ) + N b' a' m' ≤ N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks m 0 0 m') := by
      refine le_trans (add_le_add ?_ ?_) (AuxNs6770.aux_decl_49 hs Sum.isLeft Sum.isLeft ?_ (hN ..) (hN ..) (hN ..))
      · exact sub (Sum.elim b b') (Sum.elim a a')
          (fun k i => if k.isLeft = true then Matrix.fromBlocks m 0 0 m' k i else 0) Sum.inl Sum.inl
      · exact sub (Sum.elim b b') (Sum.elim a a')
          (fun k i => if k.isLeft = false then Matrix.fromBlocks m 0 0 m' k i else 0) Sum.inr Sum.inr
      · rintro (k | k) (i | i) <;> simp
    have upper : (N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks m 0 0 m') : ℝ) ≤ N b a m + N b' a' m' := by
      have e : Matrix.fromBlocks m 0 0 m' =
          (aux_sym_10991 (ι' := κ ⊕ κ') Sum.inl).transpose * m * aux_sym_10991 (ι' := ι ⊕ ι') Sum.inl +
          (aux_sym_10991 (ι' := κ ⊕ κ') Sum.inr).transpose * m' * aux_sym_10991 (ι' := ι ⊕ ι') Sum.inr := by
        classical
        ext (k | k) (i | i) <;> simp [Matrix.mul_apply, aux_sym_10991]
      rw [e]
      exact (AuxNs6770.add hs hu ht (hN ..) (hN ..) (hN ..)).trans (add_le_add (ext ..) (ext ..))
    refine ⟨NNReal.coe_injective (le_antisymm upper lower), lower.trans (AuxNs6770.aux_decl_237 hs
      (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1) 1 ?_ ?_ (hN ..))⟩
    · rintro (k | k) (i | i) <;> simp
    · refine (congrArg (AuxNs6770 F 𝒰 s u t _ _ · _) ?_).mp (hN _ _ (Matrix.fromBlocks m 0 0 m'))
      ext (k | k) (i | i) <;> simp
  · have e : Tag.up 0 ∘ b = b := funext fun k => Tag.ext rfl (add_zero _)
    simpa using AuxNs6770.shift hs c 0 (hN b a m) (e.symm ▸ hN b (Tag.up c ∘ a) m)
  · have e : Tag.up 0 ∘ a = a := funext fun k => Tag.ext rfl (add_zero _)
    simpa using AuxNs6770.shift hs 0 c (hN b a m) (e.symm ▸ hN (Tag.up c ∘ b) a m)

end aux_sym_4249.AuxNs65.MatrixTendstoNs
