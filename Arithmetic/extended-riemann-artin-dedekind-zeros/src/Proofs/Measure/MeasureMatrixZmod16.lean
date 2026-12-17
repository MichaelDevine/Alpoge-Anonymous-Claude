module
public import Proofs.Measure.MeasureIntegralZmod12
public import Proofs.Measure.MeasureZmodPrime95
public import Proofs.Measure.MeasurableMeasureIntegral82
import Proofs.Integration.IntegralZmodPrime
import Proofs.Measure.MeasureIntegrableIntegralLt7

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}
namespace aux_sym_10109
variable (S : aux_sym_10109 D)

def aux_sym_113 (γ : ℝ → ℝ≥0) (n : ℕ) : AuxNs1028.AuxNs5297 W n := fun E a =>
  aux_sym_4518 Finset.univ fun α => aux_sym_4518 Finset.univ fun j : Fin n => a (α, j) • S.G γ n (j + 1) (E α)

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ → aux_sym_1797 → ZMod (p ^ n)}

omit [W.IsDense] [DecidableEq σ] in
private theorem aux_eq_lem_9179 (γ : ℝ → ℝ≥0) (E : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    S.aux_sym_113 γ n E a = aux_sym_4518 Finset.univ fun α => S.aux_sym_215 γ n (fun j => a (α, j)) (E α) := rfl

omit [W.IsDense] in
private theorem eq_of_zmod_nnreal_lem_22 (γ : ℝ → ℝ≥0) (E : aux_sym_1797 → ZMod (p ^ n)) (a : Unit × Fin n → ℝ≥0) :
    S.aux_sym_113 γ n (fun _ : Unit => E) a = S.aux_sym_215 γ n (fun j => a ((), j)) E := by
  simp [aux_eq_lem_9179, aux_sym_4518]

omit [W.IsDense] [DecidableEq σ] in
private theorem aux_sym_9718 (γ : ℝ → ℝ≥0) (E : σ → aux_sym_1797 → ZMod (p ^ n)) (t : ℝ≥0)
    (a : σ × Fin n → ℝ≥0) :
    S.aux_sym_113 γ n E (t • a) = t • S.aux_sym_113 γ n E a := by
  rw [aux_eq_lem_9179, aux_eq_lem_9179, aux_sym_670]
  exact aux_eq_lem_11186 fun α _ => S.aux_eq_lem_5270 γ t _ (E α)

private theorem aux_sym_10549 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.aux_sym_113 γ n E (a + b) = S.aux_sym_113 γ n E a ⊞₂ S.aux_sym_113 γ n E b := by
  obtain ⟨aux_sym_4795, -⟩ := aux_iff_lem_1763.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.eq_zero_of_zmod_lem_25 hE
  rw [aux_eq_lem_9179, aux_eq_lem_9179, aux_eq_lem_9179, ← flat.aux_sym_8544 (fun α _ => mem α _ (S.aux_sym_1865 hγ (aux_sym_4795 α) _))
    fun α _ => mem α _ (S.aux_sym_1865 hγ (aux_sym_4795 α) _)]
  exact aux_eq_lem_11186 fun α _ => S.eq_of_nnreal_lem_528 hγ (aux_sym_4795 α) _ _

theorem aux_lem_3686 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.aux_sym_113 γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  have u := (aux_iff_lem_1763.1 hE).1
  obtain ⟨ℒ, flat, mem, -⟩ := S.eq_zero_of_zmod_lem_25 hE
  rw [aux_eq_lem_9179,
    flat.aux_eq_lem_3505 (Finset.mem_univ α) (mem α _ (S.aux_sym_1865 hγ (u α) _)) fun β _ hβ => ?_,
    S.eq_of_nnreal_lem_56 hγ (u α) j fun j' hj' => by simp [hj'], Pi.single_eq_same, one_smul]
  simpa [hβ, Pi.zero_def] using S.aux_lem_1866 γ (E β)

private theorem aux_sym_6209 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (hE : AuxNs2909 fun ω α => E α ω)
    (a b : σ × Fin n → ℝ≥0) : aux_sym_6129 (S.aux_sym_113 γ n E a) (S.aux_sym_113 γ' n E b) =
      ∑ x, ∑ y, (a x : ℝ) * AuxNs1028.aux_decl_156 σ n (integralPrimeNnrealDef p γ γ') x y * b y := by
  obtain ⟨aux_sym_4795, -⟩ := aux_iff_lem_1763.1 hE
  obtain ⟨ℒ, flat, mem, -, aux_sym_8686⟩ := S.eq_zero_of_zmod_lem_25 hE
  rw [aux_eq_lem_9179, aux_eq_lem_9179, flat.sum_eq_lem_423 (fun α _ => mem α _ (S.aux_sym_1865 hγ (aux_sym_4795 α) _))
    (fun α _ => mem α _ (S.aux_sym_1865 hγ' (aux_sym_4795 α) _))]
  simp only [Fintype.sum_prod_type, AuxNs1028.aux_decl_156]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : α = β
  · subst e
    rw [S.sum_of_nnreal_lem_3 hγ hγ' (aux_sym_4795 α)]
    simp
  · rw [aux_sym_8686 α β _ _ e (S.aux_sym_1865 hγ (aux_sym_4795 α) _) (S.aux_sym_1865 hγ' (aux_sym_4795 β) _)]
    simp [e]

private theorem of_nnreal_lem_11 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    AuxNs3846 (S.aux_sym_113 γ n E a) ∧ aux_sym_34 (fun ω α => E α ω) (S.aux_sym_113 γ n E a) := by
  obtain ⟨aux_sym_4795, -⟩ := aux_iff_lem_1763.1 hE
  obtain ⟨ℒ, flat, mem, hN, -⟩ := S.eq_zero_of_zmod_lem_25 hE
  exact hN _ (flat.aux_mem_lem_868 fun α _ => mem α _ (S.aux_sym_1865 hγ (aux_sym_4795 α) _))

private theorem aux_eq_lem_357 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) {τ : Type} [Fintype τ]
    (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.aux_sym_113 γ n E a = S.aux_sym_113 γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨aux_sym_4795, -⟩ := aux_iff_lem_1763.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.eq_zero_of_zmod_lem_25 hE
  refine flat.finset_eq_lem_158 i (fun α => mem α _ (S.aux_sym_1865 hγ (aux_sym_4795 α) _)) fun α hα => ?_
  exact (congrArg (S.aux_sym_215 γ n · (E α)) (funext fun j => ha (α, j) hα)).trans (S.aux_lem_1866 γ (E α))

private theorem aux_lem_15607 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) {α β : σ} (e : α ≠ β)
    (a : σ × Fin n → ℝ≥0) : S.aux_sym_113 γ n E a =
      (S.aux_sym_215 γ n (fun j => a (α, j)) (E α) ⊞₂ S.aux_sym_215 γ n (fun j => a (β, j)) (E β)) ⊞₂
      aux_sym_4518 ((Finset.univ.erase α).erase β) fun δ => S.aux_sym_215 γ n (fun j => a (δ, j)) (E δ) := by
  obtain ⟨aux_sym_4795, -⟩ := aux_iff_lem_1763.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.eq_zero_of_zmod_lem_25 hE
  exact flat.finset_eq_lem_94 e fun α => mem α _ (S.aux_sym_1865 hγ (aux_sym_4795 α) _)

private theorem eq_of_zmod_lem_172 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0)
    {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, AuxNs1028.aux_sym_5807 (fun j => a (α, j)) m ≤ AuxNs1028.aux_sym_5807 (fun j => a (β, j)) m) :
    S.aux_sym_113 γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.aux_sym_113 γ n E a := by
  have two := AuxNs4970.aux_lem_21941 hE e
  rw [S.aux_lem_15607 hγ (AuxNs4970.aux_lem_19530 hE e u χ) e, S.aux_lem_15607 hγ hE e, Function.update_self,
    Function.update_of_ne e.symm]
  have hu : (fun ω => (u : ZMod (p ^ n)) * E α ω + χ * E β ω) =
      fun ω => (u : ZMod (p ^ n)) * (E α ω + (u⁻¹ : (ZMod (p ^ n))ˣ) * χ * E β ω) := by
    funext ω
    rw [mul_add, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hu, S.eq_of_zmod_nnreal_lem_14 hγ _ u (aux_sym_3104.1 (AuxNs4970.of_zmod_lem_22 two _)).1,
    S.of_zmod_nnreal_lem_51 hγ _ ha _ _ two]
  congr 1
  exact aux_eq_lem_11186 fun δ hδ => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem nnreal_finset_exists_lem (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, aux_sym_5666 p (δ α i)) ∧
      aux_sym_7087 Ξ (S.aux_sym_113 γ n E a) (aux_sym_4518 Finset.univ fun α => nnreal_aux_3 D n (δ α) (E α)) := by
  have aux_sym_4795 := (aux_iff_lem_1763.1 hE).1
  rcases n with _ | m
  · refine ⟨0, 0, fun _ _ => AuxNs4970.aux_lem_25878, aux_iff_lem_620.2 ?_⟩
    rw [aux_eq_lem_9179]
    refine aux_eq_lem_11186 fun α _ => ?_
    simp [aux_sym_215, nnreal_aux_3]
  · have row : ∀ α, aux_sym_378 ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => by
      funext ω
      simp [aux_sym_378, Matrix.one_apply]
    have h_step_19328 : ∀ α i, aux_sym_623 i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = aux_sym_1611 p i ∘ E α := by
      intro α i
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by have := S.aux_sym_9678; omega)⟩
      have zero : aux_sym_1611 p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [aux_sym_1611]
      have one : aux_sym_1611 p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [aux_sym_1611, ZMod.val_one]
      funext ω
      simp [aux_sym_623, aux_sym_378, Matrix.one_apply, apply_ite (aux_sym_1611 p 0), zero, one]
    choose δ aux_sym_8338 aux_sym_3679 using fun α => S.nnreal_exists_lem_2 hγ (aux_sym_4795 α) fun j => a (α, j)
    have h := aux_sym_7565 hE 1 isUnit_one δ aux_sym_8338 (fun α => S.aux_sym_215 γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [row]; exact (S.of_nnreal_lem_257 hγ _).eqv.aux_sym_35 (aux_sym_4795 α))
      (fun α => by rw [row]; exact aux_sym_3679 α) (by have := S.aux_sym_9678; omega)
    simp only [h_step_19328] at h
    exact ⟨_, δ, aux_sym_8338, h⟩

theorem of_nnreal_lem_408 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    AuxNs285 (S.aux_sym_113 γ n E a) := by
  obtain ⟨Ξ, δ, hδ, aux_sym_3679⟩ := S.nnreal_finset_exists_lem hγ hE a
  have digits := AuxNs4970.aux_sym_8692 hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => aux_sym_1611 p q.2 ∘ E q.1) digits
  have sum : (aux_sym_4518 Finset.univ fun α => nnreal_aux_3 D n (δ α) (E α)) =
      aux_sym_4518 Finset.univ fun q : σ × Fin n => D.aux_sym_2265 (δ q.1 q.2) (aux_sym_1611 p q.2 ∘ E q.1) := by
    rw [flat.finset_eq_lem_2 fun q => mem _ q (hδ _ _)]
    exact aux_eq_lem_11186 fun α _ => flat.finset_eq_lem_163 fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)
  rw [sum] at aux_sym_3679
  rw [AuxNs285, aux_sym_3679.aux_decl_3.1, aux_sym_3679.aux_decl_3.2.1]
  exact finset_of_zmod_nnreal_lem_5 D (by have := S.aux_sym_9678; omega) digits (fun q => δ q.1 q.2) fun q => hδ _ _

theorem aux_sym_9699 (hγ : aux_sym_8188 p γ) (le : ∀ μ, γ μ ≤ lam) :
    AuxNs1028.ZmodDistNnrealStruct (S.aux_sym_113 γ n) (integralPrimeNnrealDef p γ γ) (integralPrimeNnrealDef_3 p γ) lam where
  add E a b hE := S.aux_sym_10549 hγ hE a b
  smul E t a _ := S.aux_sym_9718 γ E t a
  gram E a b hE := S.aux_sym_6209 hγ hγ hE a b
  sub E i a hE ha := S.aux_eq_lem_357 hγ hE i ha
  aux_sym_2144 E a g hE := by
    rw [aux_eq_lem_9179, aux_eq_lem_9179, eq_of_finset_lem_52]
    refine aux_eq_lem_11186 fun α _ => ?_
    exact (S.of_nnreal_lem_257 hγ _).eqv g _ ((aux_iff_lem_1763.1 hE).1 α)
  aux_sym_4519 E a α β u χ e hu hE ha := S.eq_of_zmod_lem_172 hγ hE a e hu.unit χ ha
  zmod_fld_5 E Z f a hE ind ha := by
    have eqv := (S.of_nnreal_lem_257 hγ fun j => a ((), j)).eqv
    have bound := (S.sum_of_nnreal_lem_4 hγ le fun j => a ((), j)).of_nnreal_lem_47 eqv (mul_le_of_le_one_right' ha)
    rw [eq_of_zmod_nnreal_lem_22, eq_of_zmod_nnreal_lem_22]
    exact eq_of_nnreal_lem_301 eqv bound hE ind f
  mod E E' a hE h_step_42058 := by
    have h := AuxNs462 (S.of_nnreal_lem_257 hγ fun j => a ((), j)).eqv
      (aux_sym_85.1 (S.sum_of_nnreal_lem_4 hγ le fun j => a ((), j))) hE h_step_42058
    rw [eq_of_zmod_nnreal_lem_22, eq_of_zmod_nnreal_lem_22]
    simpa using h
  zmod_fld_3 E Z a hE ind := by
    have hx := S.aux_sym_1865 hγ hE fun j => a ((), j)
    have cone := (S.aux_lem_5543 hE).2
    have h := dist_eq_lem_155 ind (cone _ hx).1 (aux_lem_13361 hE.1) (cone _ (hx.box (S.aux_lem_533 E))).1
      (cone _ hx).2
      (aux_sym_9660 hE.1) (aux_lem_5172 Z).1.zero (aux_sym_9660 ind.2.1)
    rw [AuxNs1028.aux_sym_5829, one_smul, eq_of_zmod_nnreal_lem_22, ← S.eq_of_nnreal_lem_144 hγ hE]
    simp [← (aux_sym_9780 ind).1] at h
    exact h.2.1
  aux_sym_778 _ _ _ _ := AuxStruct53.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod E Z a b y y' hE ind hy hy' := by
    obtain ⟨aux_sym_2268, fa⟩ := S.of_nnreal_lem_11 hγ hE a
    obtain ⟨nb, fb⟩ := S.of_nnreal_lem_11 hγ hE b
    have aux_sym_1652 := S.aux_sym_10549 hγ hE a b ▸ (S.of_nnreal_lem_11 hγ hE (a + b)).1
    exact (dist_eq_lem_155 ind aux_sym_2268 nb aux_sym_1652 fa fb hy.2 hy'.2).1
  mean E a hE := (S.of_nnreal_lem_11 hγ hE a).1.aux_sym_181
  tail E a A hE := by
    obtain ⟨int, bound⟩ := (S.of_nnreal_lem_408 hγ hE a).aux_sym_11003 2
    refine (AuxNs1028.AuxNs4032.integral_dist_le_of_integrable_lem _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem aux_eq_lem_1434 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.aux_sym_113 γ n E a := by
  have zero : S.aux_sym_113 γ n E 0 = 0 := by simpa using S.aux_sym_9718 γ E 0 0
  induction hx with
  | gen h =>
    obtain ⟨α, j, hj, rfl⟩ := h
    rcases j with _ | k
    · exact ⟨0, by rw [S.aux_sym_478 hγ ((aux_iff_lem_1763.1 hE).1 α), zero]⟩
    · exact ⟨Pi.single (α, ⟨k, hj⟩) 1, (S.aux_lem_3686 hγ hE α ⟨k, hj⟩).symm⟩
  | zero => exact ⟨0, zero.symm⟩
  | box _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (S.aux_sym_10549 hγ hE a b).symm⟩
  | smul c _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨c • a, (S.aux_sym_9718 γ E c a).symm⟩

omit [Fintype σ] in
private theorem aux_le_lem_1304 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    AuxNs1028.aux_decl_156 σ n κ x y ≤ n * κ := by
  have := x.2.isLt
  unfold AuxNs1028.aux_decl_156
  split_ifs
  · exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by omega)) hκ
  · positivity

theorem dist_sum_le_of_nnreal_lem_3 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (hE : AuxNs2909 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.aux_sym_113 γ n E a) (S.aux_sym_113 γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * aux_decl_804 p γ γ' := by
  have hd : 0 ≤ aux_decl_804 p γ γ' := MeasureTheory.integral_nonneg fun μ => sq_nonneg _
  have key : ∀ x y, AuxNs1028.aux_decl_156 σ n (aux_decl_804 p γ γ') x y = AuxNs1028.aux_decl_156 σ n (integralPrimeNnrealDef p γ γ) x y +
      AuxNs1028.aux_decl_156 σ n (integralPrimeNnrealDef p γ' γ') x y - 2 * AuxNs1028.aux_decl_156 σ n (integralPrimeNnrealDef p γ γ') x y := by
    intro x y
    rw [aux_eq_lem_16321 hγ.1 hγ'.1]
    unfold AuxNs1028.aux_decl_156
    split_ifs <;> ring
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, S.aux_sym_6209 hγ hγ hE, S.aux_sym_6209 hγ' hγ' hE,
    S.aux_sym_6209 hγ hγ' hE, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (aux_le_lem_1304 hd x y) (a x).coe_nonneg)
    (a y).coe_nonneg
  rw [key] at h
  linarith

private theorem finset_eq_of_nnreal_lem_9 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) (𝒥 : AuxNs1114 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, AuxNs2909 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (aux_sym_6937 η l) n (j + 1) E)
    (hE : AuxNs2909 fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = aux_sym_4518 Finset.univ fun q => w q • S.G (aux_sym_6937 η q.2.1) n (q.2.2 + 1) (E q.1) := by
  obtain ⟨aux_sym_4795, -⟩ := aux_iff_lem_1763.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.eq_zero_of_zmod_lem_25 hE
  have hG : ∀ q : σ × Λ × Fin n, w q • S.G (aux_sym_6937 η q.2.1) n (q.2.2 + 1) (E q.1) ∈ ℒ := fun q =>
    mem q.1 _ (.smul _ (S.aux_lem_6546 (aux_lem_17675 (hΛ _ q.2.1.2)) q.2.2.2 _))
  have one : ∀ q : σ × Λ × Fin n,
      𝒥.comb E (Pi.single q 1) = S.G (aux_sym_6937 η q.2.1) n (q.2.2 + 1) (E q.1) := by
    intro q
    rw [𝒥.sub E ⟨fun _ : Unit => q.1, fun _ _ _ => rfl⟩ _ hE fun r hr => ?_]
    · convert h q.2.1 q.2.2 (E q.1) (aux_sym_4795 q.1) using 2
      all_goals first
        | rfl
        | funext r
          simp only [Pi.single_apply, Prod.ext_iff]
          exact if_congr ⟨And.right, fun h => ⟨rfl, h⟩⟩ rfl rfl
    · have : r.1 ≠ q.1 := fun e => hr ⟨(), e.symm⟩
      simp [Prod.ext_iff, this]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, w q • Pi.single q 1) =
      aux_sym_4518 s fun q => w q • S.G (aux_sym_6937 η q.2.1) n (q.2.2 + 1) (E q.1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.aux_sym_9718 E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.aux_sym_10549 E _ _ hE, 𝒥.aux_sym_9718 E _ _ hE, one, ih,
        eq_of_finset_lem_289 flat hq fun r _ => hG r]
  rw [← part]
  congr 1
  funext r
  simp [Finset.sum_apply, Pi.single_apply]

theorem sum_eq_of_nnreal_finset_lem_6 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) (𝒥 : AuxNs1114 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, AuxNs2909 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (aux_sym_6937 η l) n (j + 1) E)
    (hE : AuxNs2909 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    AuxNs1028.aux_sym_2084 𝒥 E a = S.aux_sym_113 (∑ l ∈ Λ, (lo η l).toNNReal • aux_sym_6937 η l) n E a := by
  obtain ⟨aux_sym_4795, -⟩ := aux_iff_lem_1763.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.eq_zero_of_zmod_lem_25 hE
  have m : ∀ α (l : Λ) (j : Fin n) (c : ℝ≥0), c • S.G (aux_sym_6937 η l) n (j + 1) (E α) ∈ ℒ :=
    fun α l j c => mem α _ (.smul c (S.aux_lem_6546 (aux_lem_17675 (hΛ _ l.2)) j.2 _))
  have steps : ∀ α (j : Fin n), S.G (∑ l : Λ, (lo η l).toNNReal • aux_sym_6937 η l) n (j + 1) (E α) =
      aux_sym_4518 Finset.univ fun l : Λ => (lo η l).toNNReal • S.G (aux_sym_6937 η l) n (j + 1) (E α) := by
    intro α j
    rw [S.sum_eq_of_nnreal_finset_lem_4 (fun l _ => (aux_lem_17675 (hΛ _ l.2)).smul _) j.2 (aux_sym_4795 α)]
    exact aux_eq_lem_11186 fun l _ => S.aux_eq_lem_8545 (aux_lem_17675 (hΛ _ l.2)) _ j.2 (aux_sym_4795 α)
  rw [← Finset.sum_coe_sort Λ, AuxNs1028.aux_sym_2084, S.finset_eq_of_nnreal_lem_9 hΛ 𝒥 h hE, aux_eq_lem_9179,
    flat.finset_eq_lem_2 fun q => m _ _ _ _]
  refine aux_eq_lem_11186 fun α _ => ?_
  rw [flat.finset_eq_lem_2 fun q => m _ _ _ _, aux_sym_215, flat.eq_of_finset_lem_68 fun l _ j _ => m _ _ _ _]
  refine aux_eq_lem_11186 fun j _ => ?_
  rw [steps, aux_sym_670]
  exact aux_eq_lem_11186 fun l _ => mul_smul _ _ _

end aux_sym_10109
end aux_sym_4249.AuxNs4096
