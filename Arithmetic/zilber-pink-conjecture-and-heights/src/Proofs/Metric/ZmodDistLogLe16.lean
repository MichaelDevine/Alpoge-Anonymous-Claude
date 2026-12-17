module
public import Proofs.ZMod.ZmodPrimeNnreal43
public import Proofs.Metric.DistLogNnrealLe26

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem le_of_zmod_lem_7 {q : ℕ} [NeZero q] (X : aux_sym_1797 → ZMod q) (o : aux_sym_1797) : 0 ≤ aux_sym_1850 X o ∧ aux_sym_1850 X o < q := by
  unfold aux_sym_1850
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩

theorem finset_mem_lem_13 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') {v : ℤ} (aux_sym_6589 : |v| ≤ 3 * H) (o : aux_sym_1797) :
    auxDef_13368 H N' v o ∈ Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ)) := by
  haveI : NeZero H := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  obtain ⟨aux_sym_6612, r1⟩ := le_of_zmod_lem_7 (aux_sym_271 H 0) o
  obtain ⟨a0, a1⟩ := le_of_zmod_lem_7 (aux_sym_271 N' 1) o
  obtain ⟨aux_sym_3389, aux_sym_8407⟩ := le_of_zmod_lem_7 (aux_sym_271 N' 2) o
  have h_step_8519 : (0 : ℤ) ≤ H := by positivity
  have hY : |aux_sym_1850 (aux_sym_271 N' 2) o - aux_sym_1850 (aux_sym_271 N' 1) o| ≤ (N' : ℤ) := by
    rw [abs_le]; constructor <;> linarith
  have h_step_27127 : |v * (aux_sym_1850 (aux_sym_271 N' 2) o - aux_sym_1850 (aux_sym_271 N' 1) o)| ≤ 3 * H * N' := by
    rw [abs_mul]
    exact mul_le_mul aux_sym_6589 hY (abs_nonneg _) (by positivity)
  have h_step_35348 : (H : ℤ) * aux_sym_1850 (aux_sym_271 N' 1) o ≤ H * N' := mul_le_mul_of_nonneg_left a1.le h_step_8519
  have h_step_15888 : 0 ≤ (H : ℤ) * aux_sym_1850 (aux_sym_271 N' 1) o := mul_nonneg h_step_8519 a0
  obtain ⟨l1, aux_sym_1247⟩ := abs_le.mp h_step_27127
  rw [Finset.mem_Icc]
  unfold auxDef_13368 auxDef_3995 auxDef_10829
  push_cast
  constructor <;> nlinarith

theorem finset_card_le_lem_82 {M : ℕ} (hM : 4 ≤ M) :
    (Finset.Icc (-(3 * M : ℤ)) (4 * M)).card ≤ 3 * M * M := by
  rw [Int.card_Icc]
  have : (4 * (M : ℤ) + 1 - -(3 * M)) ≤ 3 * M * M := by
    have : (4 : ℤ) ≤ M := by exact_mod_cast hM
    nlinarith
  have h2 : ((3 * M * M : ℕ) : ℤ) = 3 * M * M := by push_cast; ring
  omega

def zmodDef_212 (p n c : ℕ) (q : ZMod (p ^ (n + 1)) × Fin c) : ℤ :=
  ((q.1.val : ℕ) : ℤ) + (p : ℤ) ^ (n + 1) * ((q.2 : ℕ) : ℤ)

theorem aux_injective_lem_70 {p n c : ℕ} [NeZero p] : Function.Injective (zmodDef_212 p n c) := by
  intro q q' h
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hQ : (0 : ℤ) < (p : ℤ) ^ (n + 1) := by positivity
  have aux_sym_6589 : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ℤ) < (p : ℤ) ^ (n + 1) := by
    intro x
    have := ZMod.val_lt x
    exact_mod_cast this
  have h1 : ((q.1.val : ℕ) : ℤ) = ((q'.1.val : ℕ) : ℤ) := by
    have := congrArg (· % (p : ℤ) ^ (n + 1)) h
    simp only [zmodDef_212] at this
    rwa [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (aux_sym_6589 _),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (aux_sym_6589 _)] at this
  have e1 : q.1 = q'.1 := ZMod.val_injective _ (by exact_mod_cast h1)
  have h2 : (p : ℤ) ^ (n + 1) * ((q.2 : ℕ) : ℤ) = (p : ℤ) ^ (n + 1) * ((q'.2 : ℕ) : ℤ) := by
    simp only [zmodDef_212] at h
    linarith
  have e2 : q.2 = q'.2 := Fin.ext (by exact_mod_cast mul_left_cancel₀ hQ.ne' h2)
  exact Prod.ext e1 e2

theorem card_eq_lem_91 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    Fintype.card ((m : finsetDef_12 H N') → Fin (AuxClass.size (m : aux_sym_247))) = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (finsetDef_12 H N') fun m => AuxClass.size m]
  unfold finsetDef_12
  rw [Finset.prod_insert (by
      rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h <;> simp [aux_sym_225] at this),
    Finset.prod_insert (by
      rw [Finset.mem_singleton]
      intro h
      have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h
      simp [aux_sym_225] at this), Finset.prod_singleton]
  have e0 : AuxClass.size (aux_sym_225 H 0) = H := by show H - 2 + 2 = H; omega
  have e1 : AuxClass.size (aux_sym_225 N' 1) = N' := by show N' - 2 + 2 = N'; omega
  have e2 : AuxClass.size (aux_sym_225 N' 2) = N' := by show N' - 2 + 2 = N'; omega
  rw [e0, e1, e2]

theorem aux_lem_5531 (H N' : ℕ) (v : ℤ) : Loc (auxDef_13368 H N' v) := by
  have h0 : Loc (aux_sym_271 H 0) := ⟨_, finset_lem_55 H 0⟩
  have h1 : Loc (aux_sym_271 N' 1) := ⟨_, finset_lem_55 N' 1⟩
  have h2 : Loc (aux_sym_271 N' 2) := ⟨_, finset_lem_55 N' 2⟩
  exact AuxNs325.aux_sym_9630 h0 (AuxNs325.aux_sym_9630 h1 h2 Prod.mk)
    (fun r aux_sym_1895 => (((r.val : ℕ) : ℤ) + (H : ℤ) * ((aux_sym_1895.1.val : ℕ) : ℤ)) + v * (((aux_sym_1895.2.val : ℕ) : ℤ) - ((aux_sym_1895.1.val : ℕ) : ℤ)))

theorem dist_log_le_of_zmod_lem_15 {K : Type} [Field K] (W : AuxStruct53 K) {p n c H N' : ℕ} [NeZero p] (hH : 2 ≤ H)
    (hN : 2 ≤ N') {Z : aux_sym_1797 → ℤ} (aux_sym_5944 : Loc Z)
    (h_step_44884 : ∀ o, Z o ∈ Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ)))
    {E : aux_sym_1797 → ZMod (p ^ (n + 1))} {R : aux_sym_1797 → Fin c} (h_step_6700 : Loc (aux_sym_352 E R)) (hc : p ^ (n + 1) * c ≤ H * N')
    {τ : ℝ} (h_step_13602 : 0 ≤ τ) (h_step_31253 : (aux_sym_297 fun o => Z o ≠ zmodDef_212 p n c (E o, R o)) ≤ τ) :
    dist (aux_sym_9505 W Z) (aux_sym_9505 W (aux_sym_352 E R)) ≤ 2 * aux_sym_406 τ (2 * Real.log (H * N') + 2) := by
  have h_step_41578 : aux_sym_1797 := fun _ => 0
  haveI : Nonempty (ZMod (p ^ (n + 1)) × Fin c) := ⟨(E h_step_41578, R h_step_41578)⟩
  have hM : 4 ≤ H * N' := by nlinarith
  have aux_sym_5417 : ∀ k : ℕ, k ≤ 3 * (H * N') * (H * N') → Real.log k ≤ 2 * Real.log (H * N') + 2 := by
    intro k hk
    have := log_le_lem_392 (by omega : 1 ≤ H * N') hk
    push_cast at this
    exact this
  refine dist_le_of_log_finset_lem_2 W aux_sym_5944 h_step_6700 (zmodDef_212 p n c) (Function.invFun (zmodDef_212 p n c))
    (Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ))) Finset.univ h_step_44884 (fun _ => Finset.mem_univ _) h_step_13602
    h_step_31253 ?_ (aux_sym_5417 _ (finset_card_le_lem_82 hM)) (aux_sym_5417 _ ?_)
  · refine (AuxNs325.aux_le_lem_3747 fun o h1 h2 => h1 ?_).trans h_step_31253
    rw [h2]
    exact (Function.leftInverse_invFun aux_injective_lem_70 (E o, R o)).symm
  · rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    nlinarith

end aux_sym_9833
