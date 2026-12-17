module
public import Proofs.ZMod.ZmodPrimeNnreal27
public import Proofs.Submodule.SubmoduleLinearMapZmod19
import Proofs.ZMod.ZmodPrimeNnrealLe8
import Proofs.Submodule.SubmoduleLinearMapZmod14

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
  unfold aux_sym_6809
  rw [AuxNs3996.finset_lem_21 S (Z := fun l : Fin d' => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l)) (aux_lem_18355 g d') hγ
    (fun l => by split_ifs; exacts [hj _, Nat.zero_le _]) (Fin.castLEEmb h)
    fun l hl => dite_eq_right fun hlt => hl ⟨⟨l, hlt⟩, Fin.ext rfl⟩]
  congr 1 with k
  simp [Fin.castLEEmb]

theorem aux_le_lem_1805 (hj : ∀ l, j l ≤ m + 1) {a : aux_sym_7019 p m} (ha : auxDef_11798 a) {i : ℕ} (hi : i ≤ m + 1)
    (h : aux_decl_292 a i ≤ aux_decl_431 g j) : i * integralPrimeNnrealDef p γ γ ≤ aux_sym_6129 (S.G γ (m + 1) i (aux_sym_4243 ι a)) (S.aux_sym_6809 γ ι g j) := by
  obtain ⟨aux_sym_7472, hout⟩ := (zmod_iff_lem_4 hj hi).1 h
  obtain ⟨e, he⟩ := (aux_iff_lem_159 (p := p)).1 (aux_lem_21026 (g.1.symm a) (m + 1))
  have hb : g.1.symm a ∈ low p m (max d e) := Finsupp.supported_mono
    (Set.Iio_subset_Iio (le_max_right _ _))
    (he ((aux_eq_lem_2083 (g.1.symm a)).ge (Submodule.mem_span_singleton_self _)))
  have hA := aux_lem_10788 (ι := ι) ha
  rw [AuxNs3996.sum_eq_lem_91 hb] at hA ⊢
  rw [S.aux_lt_lem_641 hγ hj (le_max_left d _)]
  refine AuxNs3996.finset_sum_le_of_zmod_lem_5 S (aux_lem_18355 g _) hγ
    (fun l => by split_ifs; exacts [hj _, Nat.zero_le _]) hi (fun l => ?_) hA
  by_cases hl : (l : ℕ) < d
  · simpa [hl] using aux_sym_7472 ⟨l, hl⟩
  · simpa [hl] using hout l (not_lt.1 hl)

theorem aux_eq_lem_2188 (hj : ∀ l, j l ≤ m + 1) :
    aux_sym_2804 (S.aux_sym_6809 γ ι g j) ^ 2 = integralPrimeNnrealDef p γ γ * auxDef_5109 (aux_decl_431 g j) ⊥ := by
  rw [← aux_sym_2604, aux_sym_6809, AuxNs3996.finset_sum_lem_12 S (aux_lem_18355 g d) hγ hγ hj hj, sum_eq_lem_775 hj]
  simp

private theorem aux_le_lem_4318 {g' : aux_sym_2902 p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (le : aux_decl_431 g j ≤ aux_decl_431 g' j') :
    integralPrimeNnrealDef p γ γ * auxDef_5109 (aux_decl_431 g j) ⊥ ≤ aux_sym_6129 (S.aux_sym_6809 γ ι g j) (S.aux_sym_6809 γ ι g' j') := by
  rw [sum_eq_lem_775 hj, Finset.mul_sum, aux_sym_876, aux_sym_6809]
  refine (Finset.sum_le_sum fun l _ => ?_).trans (sum_lem_175 _ _ _)
  rw [aux_sym_876, mul_comm]
  exact S.aux_le_lem_1805 hγ hj' (aux_lem_20529 g l) (hj l) ((le_iSup _ l).trans le)

private theorem aux_eq_lem_12351 {g' : aux_sym_2902 p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (e : aux_decl_431 g j = aux_decl_431 g' j') : S.aux_sym_6809 γ ι g j = S.aux_sym_6809 γ ι g' j' := by
  have h := S.aux_le_lem_4318 (ι := ι) hγ hj hj' e.le
  have n := S.aux_eq_lem_2188 (ι := ι) (g := g) hγ hj
  have n' := S.aux_eq_lem_2188 (ι := ι) (g := g') hγ hj'
  rw [← e] at n'
  unfold aux_sym_6129 at h
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem aux_eq_lem_9565 (hj : ∀ l, j l ≤ m + 1) : S.aux_sym_10777 γ ι (aux_decl_431 g j) = S.aux_sym_6809 γ ι g j := by
  have ex : ∃ q : aux_sym_2902 p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ aux_decl_431 g j = aux_decl_431 q.1 q.2.2 :=
    ⟨(g, ⟨d, j⟩), hj, rfl⟩
  unfold aux_sym_10777
  rw [dite_eq_left ex]
  exact S.aux_eq_lem_12351 hγ ex.choose_spec.1 hj ex.choose_spec.2.symm

theorem aux_eq_zero_lem_2078 : S.aux_sym_10777 γ ι (⊥ : aux_sym_10453 p m) = 0 := by
  have e : (⊥ : aux_sym_10453 p m) = aux_decl_431 (1 : aux_sym_2902 p m) (Fin.elim0 : Fin 0 → ℕ) := by simp [aux_decl_431]
  rw [e, S.aux_eq_lem_9565 hγ fun l => l.elim0, aux_sym_6809]
  simp [aux_sym_4518]

theorem aux_eq_lem_15536 {a : aux_sym_7019 p m} (ha : auxDef_11798 a) {i : ℕ} (hi : i ≤ m + 1) :
    S.aux_sym_10777 γ ι (aux_decl_292 a i) = S.G γ (m + 1) i (aux_sym_4243 ι a) := by
  obtain ⟨g, rfl⟩ := ha
  have e : aux_decl_292 (aux_sym_1256.aux_sym_53 g 0) i = aux_decl_431 g fun _ : Fin 1 => i := by simp [aux_decl_431]
  rw [e, S.aux_eq_lem_9565 hγ fun _ => hi, aux_sym_6809]
  simp [aux_sym_4518, aux_sym_4274]

theorem aux_eq_lem_5915 (h : N.FG) : AuxNs3846 (S.aux_sym_10777 γ ι N) ∧ aux_sym_34 (zmodDef_144 ι N) (S.aux_sym_10777 γ ι N) ∧
    aux_sym_2804 (S.aux_sym_10777 γ ι N) ^ 2 = integralPrimeNnrealDef p γ γ * auxDef_5109 N ⊥ := by
  obtain ⟨g, d, j, hj, rfl⟩ := AuxNs3996.aux_le_lem_4678 h
  rw [S.aux_eq_lem_9565 hγ hj]
  refine ⟨(AuxNs3996.finset_lem_8 S (aux_lem_18355 g d) hγ hj).1, ?_, S.aux_eq_lem_2188 hγ hj⟩
  refine aux_sym_34.mono (fun r hr => ?_) (aux_lem_13255 hj).2
  rw [aux_sym_6809, eq_of_finset_lem_52]
  congr 1
  funext l
  exact S.aux_lem_10548 hγ (hj l) (aux_lem_10788 (aux_lem_20529 g l)) r (funext fun ω => congrFun (congrFun hr ω) l)

theorem aux_eq_lem_15905 (h : N.FG) (g : aux_sym_2902 p m) : aux_sym_7793 _ ι g • S.aux_sym_10777 γ ι N = S.aux_sym_10777 γ ι (aux_sym_192 g N) := by
  obtain ⟨g', d, j, hj, rfl⟩ := AuxNs3996.aux_le_lem_4678 h
  rw [aux_eq_lem_4494, S.aux_eq_lem_9565 hγ hj, S.aux_eq_lem_9565 hγ hj, aux_sym_6809, aux_sym_6809, eq_of_finset_lem_52]
  congr 1 with l
  rw [(S.aux_sym_10068 hγ (hj l)).eqv _ _ (aux_lem_10788 (aux_lem_20529 g' l)), aux_eq_lem_8563]
  rfl

theorem aux_le_lem_3905 (h : N'.FG) (le : N ≤ N') :
    integralPrimeNnrealDef p γ γ * auxDef_5109 N ⊥ ≤ aux_sym_6129 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ ι N') := by
  obtain ⟨g', d', j', hj', rfl⟩ := AuxNs3996.aux_le_lem_4678 h
  obtain ⟨g, d, j, hj, rfl⟩ := AuxNs3996.aux_le_lem_4678 (aux_lem_31501 h le)
  rw [S.aux_eq_lem_9565 hγ hj, S.aux_eq_lem_9565 hγ hj']
  exact S.aux_le_lem_4318 hγ hj hj' le

theorem eq_of_nnreal_lem_539 {γ' : ℝ → ℝ≥0} (hγ' : aux_sym_8188 p γ') (le : N ≤ low p m d) :
    aux_sym_6129 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ' ι (low p m d)) = integralPrimeNnrealDef p γ γ' * auxDef_5109 N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := aux_lem_28873 le
  rw [AuxNs3996.aux_eq_lem_11951 hg hg', S.aux_eq_lem_9565 hγ hj, S.aux_eq_lem_9565 hγ' fun _ => le_rfl, aux_sym_6809, aux_sym_6809,
    AuxNs3996.finset_sum_lem_12 S (aux_lem_18355 g d) hγ hγ' hj fun _ => le_rfl, sum_eq_lem_775 hj]
  simp [hj]

theorem aux_le_lem_6992 (h : N.FG) {u : W.M.F} (hu : AuxNs3134 u) : 0 ≤ aux_sym_6129 (S.aux_sym_10777 γ ι N) u := by
  obtain ⟨g, d, j, hj, rfl⟩ := AuxNs3996.aux_le_lem_4678 h
  rw [S.aux_eq_lem_9565 hγ hj, aux_sym_6809, aux_sym_876]
  refine (Finset.sum_nonneg fun l _ => ?_).trans (sum_lem_175 _ _ _)
  rw [aux_sym_876]
  exact aux_le_lem_4315 (S.aux_sym_10068 hγ (hj l)) (S.aux_sym_5971 hγ hγ le_rfl le_rfl (hj l))
    (aux_lem_10788 (aux_lem_20529 g l)) hu

theorem aux_eq_lem_3090 (h : N ≤ low p m d) :
    aux_sym_6129 (aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d))) (S.aux_sym_10777 γ ι N) = integralPrimeNnrealDef_3 p γ * auxDef_5109 N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := aux_lem_28873 h
  obtain ⟨f, f'⟩ := AuxNs3996.aux_lem_32114 (ι := ι) hg hg'
  rw [aux_eq_lem_12077 f f', S.aux_eq_lem_9565 hγ hj, aux_sym_6809,
    AuxNs3996.finset_sum_lem_4 S (aux_lem_18355 g d) hγ hj, sum_eq_lem_775 hj]

end aux_sym_10109
end aux_sym_4249.AuxNs4096
