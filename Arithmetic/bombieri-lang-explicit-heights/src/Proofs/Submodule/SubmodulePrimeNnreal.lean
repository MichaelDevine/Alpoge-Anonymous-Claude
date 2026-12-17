module
public import Proofs.ZMod.ZmodPrimeNnreal4
public import Proofs.Submodule.SubmoduleLinearMapZmod8
import Proofs.Norm.ZmodPrimeNormLe
import Proofs.Submodule.SubmodulePrimeFinsetIff

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}
namespace aux_sym_10109
variable (S : aux_sym_10109 D) (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ)

def aux_sym_6809 (g : aux_sym_2902 p m) {d : ℕ} (j : Fin d → ℕ) : W.M.F :=
  aux_sym_4518 Finset.univ fun l : Fin d => S.G γ (m + 1) (j l) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l))

open Classical in
def aux_sym_10777 (N : aux_sym_10453 p m) : W.M.F :=
  if h : ∃ q : aux_sym_2902 p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ N = aux_decl_431 q.1 q.2.2 then
    S.aux_sym_6809 γ ι h.choose.1 h.choose.2.2 else 0

variable {γ} {ι} [W.IsDense] (hγ : aux_sym_8188 p γ) {g : aux_sym_2902 p m} {d : ℕ} {j : Fin d → ℕ} {N N' : aux_sym_10453 p m}
include hγ

private theorem aux_lt_lem_641 (hj : ∀ l, j l ≤ m + 1) {d' : ℕ} (h : d ≤ d') :
    S.aux_sym_6809 γ ι g j = S.aux_sym_6809 γ ι g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  refine Eq.symm ((AuxNs3996.finset_lem_21 S (aux_lem_18355 g d') hγ (fun l => ?_) (Fin.castLEEmb h) fun l hl => ?_).trans
    (aux_eq_lem_11186 fun l _ => by simp))
  · split_ifs
    exacts [hj _, Nat.zero_le _]
  · exact dite_eq_right fun lt => hl ⟨⟨l, lt⟩, rfl⟩

theorem aux_le_lem_1805 (hj : ∀ l, j l ≤ m + 1) {a : aux_sym_7019 p m} (ha : auxDef_11798 a) {i : ℕ} (hi : i ≤ m + 1)
    (h : aux_decl_292 a i ≤ aux_decl_431 g j) : i * integralPrimeNnrealDef p γ γ ≤ aux_sym_6129 (S.G γ (m + 1) i (aux_sym_4243 ι a)) (S.aux_sym_6809 γ ι g j) := by
  obtain ⟨d₀, hd₀⟩ := aux_iff_lem_159.1 (Submodule.fg_span_singleton (g.1.symm a))
  have low : g.1.symm a ∈ low p m (max d d₀) := AuxNs3996.aux_lem_8707.2 fun l hl =>
    AuxNs3996.aux_lem_8707.1 (hd₀ (Submodule.mem_span_singleton_self _)) l ((le_max_right d d₀).trans hl)
  rw [aux_lt_lem_518 (le_max_left d d₀)] at h
  rw [S.aux_lt_lem_641 hγ hj (le_max_left d d₀)]
  have hj' : ∀ l : Fin (max d d₀), (if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0) ≤ m + 1 := fun l => by
    split_ifs
    exacts [hj _, Nat.zero_le _]
  have aux_sym_4795 := aux_lem_10788 (ι := ι) ha
  rw [AuxNs3996.sum_eq_lem_91 low] at aux_sym_4795 ⊢
  exact AuxNs3996.finset_sum_le_of_zmod_lem_5 S (aux_lem_18355 g _) hγ hj' hi ((zmod_iff_lem_4 hj' hi).1 h).1 aux_sym_4795
theorem aux_eq_lem_2188 (hj : ∀ l, j l ≤ m + 1) : aux_sym_2804 (S.aux_sym_6809 γ ι g j) ^ 2 = integralPrimeNnrealDef p γ γ * auxDef_5109 (aux_decl_431 g j) ⊥ := by
  rw [← aux_sym_2604, sum_eq_lem_775 hj, aux_sym_6809, AuxNs3996.finset_sum_lem_12 S (aux_lem_18355 g d) hγ hγ hj hj]
  simp only [min_self]

private theorem aux_le_lem_4318 {g' : aux_sym_2902 p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (le : aux_decl_431 g j ≤ aux_decl_431 g' j') :
    integralPrimeNnrealDef p γ γ * auxDef_5109 (aux_decl_431 g j) ⊥ ≤ aux_sym_6129 (S.aux_sym_6809 γ ι g j) (S.aux_sym_6809 γ ι g' j') := by
  rw [aux_sym_876, sum_eq_lem_775 hj, mul_comm, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (sum_lem_175 _ _ _)
  rw [aux_sym_876]
  exact S.aux_le_lem_1805 hγ hj' (aux_lem_20529 g l) (hj l) ((le_iSup (fun l : Fin d => aux_decl_292 (aux_sym_1256.aux_sym_53 g l) (j l)) l).trans le)

private theorem aux_eq_lem_12351 {g' : aux_sym_2902 p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (e : aux_decl_431 g j = aux_decl_431 g' j') : S.aux_sym_6809 γ ι g j = S.aux_sym_6809 γ ι g' j' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_lem, S.aux_eq_lem_2188 hγ hj, S.aux_eq_lem_2188 hγ hj', ← e]
  linarith [S.aux_le_lem_4318 (ι := ι) hγ hj hj' e.le]

theorem aux_eq_lem_9565 (hj : ∀ l, j l ≤ m + 1) : S.aux_sym_10777 γ ι (aux_decl_431 g j) = S.aux_sym_6809 γ ι g j := by
  have ex : ∃ q : aux_sym_2902 p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ aux_decl_431 g j = aux_decl_431 q.1 q.2.2 :=
    ⟨(g, ⟨d, j⟩), hj, rfl⟩
  rw [aux_sym_10777, dite_eq_left ex]
  exact S.aux_eq_lem_12351 hγ ex.choose_spec.1 hj ex.choose_spec.2.symm
theorem aux_eq_zero_lem_2078 : S.aux_sym_10777 γ ι (⊥ : aux_sym_10453 p m) = 0 := by
  rw [show (⊥ : aux_sym_10453 p m) = aux_decl_431 1 (Fin.elim0 : Fin 0 → ℕ) from (iSup_of_empty _).symm,
    S.aux_eq_lem_9565 hγ fun l => l.elim0, aux_sym_6809, Finset.univ_eq_empty, aux_sym_8059]
theorem aux_eq_lem_15536 {a : aux_sym_7019 p m} (ha : auxDef_11798 a) {i : ℕ} (hi : i ≤ m + 1) :
    S.aux_sym_10777 γ ι (aux_decl_292 a i) = S.G γ (m + 1) i (aux_sym_4243 ι a) := by
  obtain ⟨g, rfl⟩ := ha
  have line : aux_decl_292 (aux_sym_1256.aux_sym_53 g 0) i = aux_decl_431 g fun _ : Fin 1 => i :=
    (iSup_unique (f := fun l : Fin 1 => aux_decl_292 (aux_sym_1256.aux_sym_53 g l) i)).symm
  rw [line, S.aux_eq_lem_9565 hγ fun _ => hi, aux_sym_6809, Finset.univ_unique, aux_eq_lem_1467]
  rfl
theorem aux_eq_lem_5915 (h : N.FG) : AuxNs3846 (S.aux_sym_10777 γ ι N) ∧ aux_sym_34 (zmodDef_144 ι N) (S.aux_sym_10777 γ ι N) ∧
    aux_sym_2804 (S.aux_sym_10777 γ ι N) ^ 2 = integralPrimeNnrealDef p γ γ * auxDef_5109 N ⊥ := by
  obtain ⟨g, d, j, hj, rfl⟩ := AuxNs3996.aux_le_lem_4678 h
  rw [S.aux_eq_lem_9565 hγ hj]
  refine ⟨(AuxNs3996.finset_lem_8 S (aux_lem_18355 g d) hγ hj).1, (aux_lem_5172 _).1.aux_sym_4518 fun l _ => ?_, S.aux_eq_lem_2188 hγ hj⟩
  exact (S.aux_lem_10548 hγ (hj l) (aux_lem_10788 (aux_lem_20529 g l))).mono fun ω ω' e =>
    congrFun ((aux_lem_13255 hj).2 ω ω' e) l
theorem aux_eq_lem_15905 (h : N.FG) (g : aux_sym_2902 p m) : aux_sym_7793 _ ι g • S.aux_sym_10777 γ ι N = S.aux_sym_10777 γ ι (aux_sym_192 g N) := by
  obtain ⟨g', d, j, hj, rfl⟩ := AuxNs3996.aux_le_lem_4678 h
  rw [aux_eq_lem_4494, S.aux_eq_lem_9565 hγ hj, S.aux_eq_lem_9565 hγ hj, aux_sym_6809, eq_of_finset_lem_52]
  refine aux_eq_lem_11186 fun l _ => ?_
  rw [(S.aux_sym_10068 hγ (hj l)).eqv _ _ (aux_lem_10788 (aux_lem_20529 g' l)), aux_eq_lem_8563]
  rfl
theorem aux_le_lem_3905 (h : N'.FG) (le : N ≤ N') : integralPrimeNnrealDef p γ γ * auxDef_5109 N ⊥ ≤ aux_sym_6129 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ ι N') := by
  obtain ⟨g, d, j, hj, rfl⟩ := AuxNs3996.aux_le_lem_4678 (aux_lem_31501 h le)
  obtain ⟨g', d', j', hj', rfl⟩ := AuxNs3996.aux_le_lem_4678 h
  rw [S.aux_eq_lem_9565 hγ hj, S.aux_eq_lem_9565 hγ hj']
  exact S.aux_le_lem_4318 hγ hj hj' le
theorem eq_of_nnreal_lem_539 {γ' : ℝ → ℝ≥0} (hγ' : aux_sym_8188 p γ') (le : N ≤ low p m d) :
    aux_sym_6129 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ' ι (low p m d)) = integralPrimeNnrealDef p γ γ' * auxDef_5109 N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := aux_lem_28873 le
  rw [AuxNs3996.aux_eq_lem_11951 hg hg', S.aux_eq_lem_9565 hγ hj, S.aux_eq_lem_9565 hγ' fun _ => le_rfl, sum_eq_lem_775 hj, aux_sym_6809, aux_sym_6809,
    AuxNs3996.finset_sum_lem_12 S (aux_lem_18355 g d) hγ hγ' hj fun _ => le_rfl]
  simp only [min_eq_left (hj _)]
theorem aux_le_lem_6992 (h : N.FG) {u : W.M.F} (hu : AuxNs3134 u) : 0 ≤ aux_sym_6129 (S.aux_sym_10777 γ ι N) u := by
  obtain ⟨g, d, j, hj, rfl⟩ := AuxNs3996.aux_le_lem_4678 h
  rw [S.aux_eq_lem_9565 hγ hj, aux_sym_876]
  refine le_trans (Finset.sum_nonneg fun l _ => ?_) (sum_lem_175 _ _ _)
  rw [aux_sym_876]
  exact aux_le_lem_4315 (S.aux_sym_10068 hγ (hj l)) (S.aux_sym_5971 hγ hγ le_rfl le_rfl (hj l)) (aux_lem_10788 (aux_lem_20529 g l)) hu
theorem aux_eq_lem_3090 (h : N ≤ low p m d) :
    aux_sym_6129 (aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d))) (S.aux_sym_10777 γ ι N) = integralPrimeNnrealDef_3 p γ * auxDef_5109 N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := aux_lem_28873 h
  rw [S.aux_eq_lem_9565 hγ hj, sum_eq_lem_775 hj, aux_eq_lem_12077 (AuxNs3996.aux_lem_32114 hg hg').1 (AuxNs3996.aux_lem_32114 hg hg').2, aux_sym_6809,
    AuxNs3996.finset_sum_lem_4 S (aux_lem_18355 g d) hγ hj]

end aux_sym_10109
end aux_sym_4249.AuxNs4096
