module
public import Proofs.Measure.MeasureZmodPrime47
public import Proofs.Measure.MeasureIntegralZmod
public import Proofs.Measure.MeasurableMeasureIntegralEq6
import Proofs.ZMod.ZmodPrimeNnreal2
import Proofs.Measure.MeasureIntegrableIntegralLt3

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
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
  rw [aux_eq_lem_9179, Finset.univ_unique, aux_eq_lem_1467]

omit [W.IsDense] [DecidableEq σ] in
private theorem aux_sym_9718 (γ : ℝ → ℝ≥0) (E : σ → aux_sym_1797 → ZMod (p ^ n)) (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) :
    S.aux_sym_113 γ n E (t • a) = t • S.aux_sym_113 γ n E a := by
  rw [aux_eq_lem_9179, aux_eq_lem_9179, aux_sym_670]
  exact aux_eq_lem_11186 fun α _ => S.aux_eq_lem_5270 γ t _ _

private theorem aux_sym_10549 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.aux_sym_113 γ n E (a + b) = S.aux_sym_113 γ n E a ⊞₂ S.aux_sym_113 γ n E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.eq_zero_of_zmod_lem_25 hE
  have aux_sym_4795 := (aux_iff_lem_1763.1 hE).1
  rw [aux_eq_lem_9179, aux_eq_lem_9179, aux_eq_lem_9179, ← flat.aux_sym_8544 (fun α _ => mem α _ (S.aux_sym_1865 hγ (aux_sym_4795 α) _))
    fun α _ => mem α _ (S.aux_sym_1865 hγ (aux_sym_4795 α) _)]
  exact aux_eq_lem_11186 fun α _ => S.eq_of_nnreal_lem_528 hγ (aux_sym_4795 α) _ _

theorem aux_lem_3686 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.aux_sym_113 γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.eq_zero_of_zmod_lem_25 hE
  have aux_sym_4795 := (aux_iff_lem_1763.1 hE).1
  rw [aux_eq_lem_9179, flat.aux_eq_lem_3505 (Finset.mem_univ α) (mem α _ (S.aux_sym_1865 hγ (aux_sym_4795 α) _)) fun β _ e => by
    rw [← S.aux_lem_1866 γ (E β)]
    exact congrArg (S.aux_sym_215 γ n · (E β)) (funext fun k => by simp [e]),
    S.eq_of_nnreal_lem_56 hγ (aux_sym_4795 α) j fun k e => by simp [e], Pi.single_eq_same, one_smul]

private theorem aux_sym_6209 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (hE : AuxNs2909 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    aux_sym_6129 (S.aux_sym_113 γ n E a) (S.aux_sym_113 γ' n E b) = ∑ x, ∑ y, (a x : ℝ) * AuxNs1028.aux_decl_156 σ n (integralPrimeNnrealDef p γ γ') x y * b y := by
  obtain ⟨ℒ, flat, mem, -, aux_sym_8686⟩ := S.eq_zero_of_zmod_lem_25 hE
  have aux_sym_4795 := (aux_iff_lem_1763.1 hE).1
  rw [aux_eq_lem_9179, aux_eq_lem_9179, flat.sum_eq_lem_423 (fun α _ => mem α _ (S.aux_sym_1865 hγ (aux_sym_4795 α) _))
    fun α _ => mem α _ (S.aux_sym_1865 hγ' (aux_sym_4795 α) _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e =>
    aux_sym_8686 α β _ _ e.symm (S.aux_sym_1865 hγ (aux_sym_4795 α) _) (S.aux_sym_1865 hγ' (aux_sym_4795 β) _), S.sum_of_nnreal_lem_3 hγ hγ' (aux_sym_4795 α)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e => by
    simp [AuxNs1028.aux_decl_156, e.symm]]
  simp [AuxNs1028.aux_decl_156]

private theorem of_nnreal_lem_11 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    AuxNs3846 (S.aux_sym_113 γ n E a) ∧ aux_sym_34 (fun ω α => E α ω) (S.aux_sym_113 γ n E a) :=
  let ⟨_, flat, mem, hN, _⟩ := S.eq_zero_of_zmod_lem_25 hE
  hN _ (flat.aux_mem_lem_868 fun α _ => mem α _ (S.aux_sym_1865 hγ ((aux_iff_lem_1763.1 hE).1 α) _))

private theorem aux_eq_lem_357 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.aux_sym_113 γ n E a = S.aux_sym_113 γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.eq_zero_of_zmod_lem_25 hE
  exact flat.finset_eq_lem_158 (u := fun α => S.aux_sym_215 γ n (fun j => a (α, j)) (E α)) i
    (fun α => mem α _ (S.aux_sym_1865 hγ ((aux_iff_lem_1763.1 hE).1 α) _)) fun α hα => by
      rw [show (fun j => a (α, j)) = 0 from funext fun j => ha (α, j) hα, aux_lem_1866]

private theorem aux_lem_15607 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.aux_sym_113 γ n E a = (S.aux_sym_215 γ n (fun j => a (α, j)) (E α) ⊞₂ S.aux_sym_215 γ n (fun j => a (β, j)) (E β)) ⊞₂
      aux_sym_4518 ((Finset.univ.erase α).erase β) fun δ => S.aux_sym_215 γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.eq_zero_of_zmod_lem_25 hE
  flat.finset_eq_lem_94 (u := fun δ => S.aux_sym_215 γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.aux_sym_1865 hγ ((aux_iff_lem_1763.1 hE).1 δ) _)

private theorem eq_of_zmod_lem_172 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, AuxNs1028.aux_sym_5807 (fun j => a (α, j)) m ≤ AuxNs1028.aux_sym_5807 (fun j => a (β, j)) m) :
    S.aux_sym_113 γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.aux_sym_113 γ n E a := by
  have two := AuxNs4970.aux_lem_21941 hE e
  rw [S.aux_lem_15607 hγ (AuxNs4970.aux_lem_19530 hE e u χ) e, S.aux_lem_15607 hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, S.of_zmod_nnreal_lem_51 hγ χ ha _ _ (by simpa using AuxNs4970.aux_lem_15142 two u 0),
    S.eq_of_zmod_nnreal_lem_14 hγ _ u (aux_sym_3104.1 two).1]
  refine congrArg _ (aux_eq_lem_11186 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem nnreal_finset_exists_lem (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, aux_sym_5666 p (δ α i)) ∧
      aux_sym_7087 Ξ (S.aux_sym_113 γ n E a) (aux_sym_4518 Finset.univ fun α => nnreal_aux_3 D n (δ α) (E α)) := by
  have aux_sym_4795 := (aux_iff_lem_1763.1 hE).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.aux_sym_9678
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => AuxNs4970.aux_lem_25878, aux_iff_lem_620.2 (aux_eq_lem_11186 fun α _ => ?_)⟩
    rw [nnreal_aux_3, Finset.univ_eq_empty, aux_sym_8059, Finset.range_zero, aux_sym_8059]
  | succ m =>
    have one : ∀ α, aux_sym_378 ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [aux_sym_378, Matrix.one_apply]
    have aux_sym_2273 : ∀ α i, aux_sym_623 i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = aux_sym_1611 p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : aux_sym_1611 p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [aux_sym_1611]
      have d₁ : aux_sym_1611 p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [aux_sym_1611, ZMod.val_one]
      funext ω
      simp [aux_sym_623, aux_sym_378, Matrix.one_apply, apply_ite (aux_sym_1611 p 0), d₀, d₁]
    choose δ aux_sym_8338 aux_sym_3679 using fun α => S.nnreal_exists_lem_2 hγ (aux_sym_4795 α) fun j => a (α, j)
    have := aux_sym_7565 hE 1 isUnit_one δ aux_sym_8338 (fun α => S.aux_sym_215 γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [one]; exact (S.of_nnreal_lem_257 hγ _).eqv.aux_sym_35 (aux_sym_4795 α)) (fun α => by rw [one]; exact aux_sym_3679 α) hp
    simp only [aux_sym_2273] at this
    exact ⟨_, δ, aux_sym_8338, this⟩

theorem of_nnreal_lem_408 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    AuxNs285 (S.aux_sym_113 γ n E a) := by
  obtain ⟨Ξ, δ, hδ, aux_sym_3679⟩ := S.nnreal_finset_exists_lem hγ hE a
  have digits := AuxNs4970.aux_sym_8692 hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => aux_sym_1611 p q.2 ∘ E q.1) digits
  have aux_sym_8417 := finset_of_zmod_nnreal_lem_5 D (le_trans (by norm_num) S.aux_sym_9678) (E := fun q : σ × Fin n => aux_sym_1611 p q.2 ∘ E q.1) digits
    (fun q => δ q.1 q.2) fun q => hδ _ _
  rw [flat.finset_eq_lem_2 fun q => mem _ q (hδ _ _)] at aux_sym_8417
  rw [aux_eq_lem_11186 (u := fun α => nnreal_aux_3 D n (δ α) (E α)) fun α _ =>
    flat.finset_eq_lem_163 fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)] at aux_sym_3679
  rwa [AuxNs285, aux_sym_3679.aux_decl_3.1, aux_sym_3679.aux_decl_3.2.1]

theorem aux_sym_9699 (hγ : aux_sym_8188 p γ) (le : ∀ μ, γ μ ≤ lam) : AuxNs1028.ZmodDistNnrealStruct (S.aux_sym_113 γ n) (integralPrimeNnrealDef p γ γ) (integralPrimeNnrealDef_3 p γ) lam where
  add _ a b hE := S.aux_sym_10549 hγ hE a b
  smul E t a _ := S.aux_sym_9718 γ E t a
  gram _ a b hE := S.aux_sym_6209 hγ hγ hE a b
  sub _ i _ hE ha := S.aux_eq_lem_357 hγ hE i ha
  aux_sym_2144 E a g hE := by
    rw [aux_eq_lem_9179, eq_of_finset_lem_52]
    exact aux_eq_lem_11186 fun α _ => (S.of_nnreal_lem_257 hγ _).eqv g _ ((aux_iff_lem_1763.1 hE).1 α)
  aux_sym_4519 E a α β u χ e hu hE ha := by
    obtain ⟨u, rfl⟩ := hu
    exact S.eq_of_zmod_lem_172 hγ hE a e u χ ha
  zmod_fld_5 E Z f a hE ind ha := by
    rw [eq_of_zmod_nnreal_lem_22, eq_of_zmod_nnreal_lem_22]
    have eqv := (S.of_nnreal_lem_257 hγ fun j => a ((), j)).eqv
    exact eq_of_nnreal_lem_301 eqv ((S.sum_of_nnreal_lem_4 hγ le _).of_nnreal_lem_47 eqv (mul_le_of_le_one_right' ha)) hE ind f
  mod E E' a hE h_step_42058 := by
    rw [eq_of_zmod_nnreal_lem_22, eq_of_zmod_nnreal_lem_22]
    simpa using AuxNs462 (S.of_nnreal_lem_257 hγ _).eqv (aux_sym_85.1 (S.sum_of_nnreal_lem_4 hγ le fun j => a ((), j))) hE h_step_42058
  zmod_fld_3 E Z a hE ind := by
    have mem := S.aux_sym_1865 hγ hE fun j => a ((), j)
    have sub := (S.aux_lem_5543 hE).2
    have prod := dist_eq_lem_155 ind (sub _ mem).1 (aux_lem_13361 hE.1) (sub _ (mem.box (S.aux_lem_533 E))).1 (sub _ mem).2
      (aux_sym_9660 hE.1) (aux_lem_5172 Z).1.zero (aux_sym_9660 ind.2.1)
    rw [AuxNs1028.aux_sym_5829, one_smul, eq_of_zmod_nnreal_lem_22, ← S.eq_of_nnreal_lem_144 hγ hE]
    refine (congrArg _ (aux_sym_9780 ind).1).trans ?_
    simpa using prod.2.1
  aux_sym_778 _ _ _ _ := AuxStruct53.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' :=
    (dist_eq_lem_155 ind (S.of_nnreal_lem_11 hγ hE a).1 (S.of_nnreal_lem_11 hγ hE b).1 (S.aux_sym_10549 hγ hE a b ▸ (S.of_nnreal_lem_11 hγ hE _).1)
      (S.of_nnreal_lem_11 hγ hE a).2 (S.of_nnreal_lem_11 hγ hE b).2 hy.2 hy'.2).1
  mean _ a hE := (S.of_nnreal_lem_11 hγ hE a).1.aux_sym_181
  tail _ a A hE := by
    obtain ⟨int, bound⟩ := (S.of_nnreal_lem_408 hγ hE a).aux_sym_11003 2
    refine (AuxNs1028.AuxNs4032.integral_dist_le_of_integrable_lem _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem aux_eq_lem_1434 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.aux_sym_113 γ n E a := by
  have zero : 0 = S.aux_sym_113 γ n E 0 := (aux_eq_zero_lem_1626 fun α _ => S.aux_lem_1866 γ (E α)).symm
  induction hx with
  | gen h =>
    obtain ⟨α, _ | j, hj, rfl⟩ := h
    · exact ⟨0, (S.aux_sym_478 hγ ((aux_iff_lem_1763.1 hE).1 α)).trans zero⟩
    · exact ⟨_, (S.aux_lem_3686 hγ hE α ⟨j, hj⟩).symm⟩
  | zero => exact ⟨0, zero⟩
  | box _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := ih'
    exact ⟨a + b, (S.aux_sym_10549 hγ hE a b).symm⟩
  | smul c _ ih =>
    obtain ⟨a, rfl⟩ := ih
    exact ⟨c • a, (S.aux_sym_9718 γ E c a).symm⟩

omit [Fintype σ] in
private theorem aux_le_lem_1304 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) : AuxNs1028.aux_decl_156 σ n κ x y ≤ n * κ := by
  rw [AuxNs1028.aux_decl_156]
  split_ifs
  · have : min (x.2 : ℕ) y.2 + 1 ≤ n := (min_le_left _ _).trans_lt x.2.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hκ
  · positivity

theorem dist_sum_le_of_nnreal_lem_3 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (hE : AuxNs2909 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.aux_sym_113 γ n E a) (S.aux_sym_113 γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * aux_decl_804 p γ γ' := by
  have nonneg : 0 ≤ aux_decl_804 p γ γ' := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have gram : ∀ x y, AuxNs1028.aux_decl_156 σ n (aux_decl_804 p γ γ') x y =
      AuxNs1028.aux_decl_156 σ n (integralPrimeNnrealDef p γ γ) x y + AuxNs1028.aux_decl_156 σ n (integralPrimeNnrealDef p γ' γ') x y - 2 * AuxNs1028.aux_decl_156 σ n (integralPrimeNnrealDef p γ γ') x y := fun x y => by
    simp only [AuxNs1028.aux_decl_156, aux_eq_lem_16321 hγ.1 hγ'.1]
    split_ifs <;> ring
  calc dist (S.aux_sym_113 γ n E a) (S.aux_sym_113 γ' n E a) ^ 2
      = ∑ x, ∑ y, (a x : ℝ) * AuxNs1028.aux_decl_156 σ n (aux_decl_804 p γ γ') x y * a y := by
        rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, S.aux_sym_6209 hγ hγ hE, S.aux_sym_6209 hγ' hγ' hE, S.aux_sym_6209 hγ hγ' hE]
        simp only [gram, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x, ∑ y, (a x : ℝ) * (n * aux_decl_804 p γ γ') * a y := by
        gcongr with x _ y _
        exact aux_le_lem_1304 nonneg x y
    _ = n * (∑ q, (a q : ℝ)) ^ 2 * aux_decl_804 p γ γ' := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private theorem finset_eq_of_nnreal_lem_9 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) (𝒥 : AuxNs1114 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, AuxNs2909 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (aux_sym_6937 η l) n (j + 1) E)
    (hE : AuxNs2909 fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = aux_sym_4518 Finset.univ fun q => w q • S.G (aux_sym_6937 η q.2.1) n (q.2.2 + 1) (E q.1) := by
  classical
  obtain ⟨ℒ, flat, mem, -⟩ := S.eq_zero_of_zmod_lem_25 hE
  have single : ∀ (q : σ × Λ × Fin n) (t : ℝ≥0),
      𝒥.comb E (Pi.single q t) = t • S.G (aux_sym_6937 η q.2.1) n (q.2.2 + 1) (E q.1) := fun ⟨α, l, j⟩ t => by
    rw [← h l j _ ((aux_iff_lem_1763.1 hE).1 α), show Pi.single (α, l, j) t = t • (Pi.single (α, l, j) 1 : _ → ℝ≥0) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], 𝒥.aux_sym_9718 E t _ hE,
      𝒥.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => Pi.single_eq_of_ne
        (fun e => hq ⟨(), (congrArg Prod.fst e).symm⟩) _]
    congr 2
    funext q
    change (Pi.single (α, l, j) 1 : σ × Λ × Fin n → ℝ≥0) (α, q.2) = _
    simp [Pi.single_apply]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, Pi.single q (w q)) =
      aux_sym_4518 s fun q => w q • S.G (aux_sym_6937 η q.2.1) n (q.2.2 + 1) (E q.1) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.aux_sym_9718 E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.aux_sym_10549 E _ _ hE, ih, single, eq_of_finset_lem_289 flat hq fun q _ =>
        mem q.1 _ (S.aux_lem_6181 (aux_lem_17675 (hΛ _ q.2.1.2)) _ _ _)]
  rw [← part, Finset.univ_sum_single]

theorem sum_eq_of_nnreal_finset_lem_6 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) (𝒥 : AuxNs1114 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, AuxNs2909 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (aux_sym_6937 η l) n (j + 1) E)
    (hE : AuxNs2909 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    AuxNs1028.aux_sym_2084 𝒥 E a = S.aux_sym_113 (∑ l ∈ Λ, (lo η l).toNNReal • aux_sym_6937 η l) n E a := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.eq_zero_of_zmod_lem_25 hE
  have aux_sym_4795 := (aux_iff_lem_1763.1 hE).1
  have pf : ∀ l : Λ, aux_sym_8188 p (aux_sym_6937 η l) := fun l => aux_lem_17675 (hΛ l l.2)
  have term : ∀ α (l : Λ) (j : Fin n) (t : ℝ≥0), t • S.G (aux_sym_6937 η l) n (j + 1) (E α) ∈ ℒ := fun α l j t =>
    mem α _ (S.aux_lem_6181 (pf l) t j _)
  rw [AuxNs1028.aux_sym_2084, S.finset_eq_of_nnreal_lem_9 hΛ 𝒥 h hE, flat.finset_eq_lem_2 fun q : σ × Λ × Fin n => term q.1 q.2.1 q.2.2 _, aux_sym_113]
  refine aux_eq_lem_11186 fun α _ => ?_
  rw [flat.finset_eq_lem_2 fun q : Λ × Fin n => term α q.1 q.2 _, flat.eq_of_finset_lem_68 fun l _ j _ => term α l j _]
  refine aux_eq_lem_11186 fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, S.sum_eq_of_nnreal_finset_lem_4 (fun (l : Λ) _ => (pf l).smul _) j.2 (aux_sym_4795 α), aux_sym_670]
  exact aux_eq_lem_11186 fun l _ => by rw [S.aux_eq_lem_8545 (pf l) _ j.2 (aux_sym_4795 α), mul_smul]

end aux_sym_10109
end aux_sym_4249.AuxNs4096
