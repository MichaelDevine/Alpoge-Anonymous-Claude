module

public import Proofs.Topology.EventuallyFilterLogLe5
public import Proofs.Topology.EventuallyFilterExp5

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs1051

noncomputable def euclideanDef_4 (l : aux_sym_7379) : AuxNs119 := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace AuxNs2925

variable {m : ℕ}

def auxDef_5503 (m : ℕ) (e b : Bool) : aux_sym_6503 m := aux_sym_161 m (!b) (e != b)

def aux_decl_431 (m : ℕ) (A : Type) [DecidableEq A] : (aux_sym_6503 m → Bool → A) → ℚ :=
  aux_decl_662 (auxDef_5503 m) fun _ => A

def aux_decl_205 (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] :
    (aux_sym_6503 m → (aux_sym_340 (2 * m) → A) × (Bool → B)) → ℚ :=
  aux_sym_6806 (push auxDef_7965 (aux_sym_51 (2 * m) A)) (aux_decl_431 m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem log_card_eq_lem_17 [Nonempty A] (F : AuxStruct18 (aux_sym_6503 m)) :
    F.val (aux_sym_2072 (aux_decl_431 m A) id) = auxDef_6804 F.d * Real.log (Fintype.card A) := by
  simp [aux_decl_431, F.aux_decl_662, Fintype.sum_bool, auxDef_5503, auxDef_6804, add_mul]

theorem log_card_le_lem_8 [Nonempty A] {g : ℕ} (F : AuxStruct18 P) (y : aux_sym_340 g → P) :
    ∑ e : Fin 2 × Fin g,
        F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (aux_sym_2072 (aux_sym_51 g A) y) := by
  have h :=
    F.aux_decl_662 (fun (e : Fin 2 × Fin g) (b : Bool) => ((e.1, b, e.2) : aux_sym_340 g)) (fun _ => A) y
  exact h.symm.trans_le <| F.aux_sym_81 (AuxNs451.sub' (fun (v : aux_sym_340 g) x => x (v.1, v.2.2)) fun x =>
    if_congr ⟨fun h i j => (h (i, j)).symm, fun h (e : Fin 2 × Fin g) => (h e.1 e.2).symm⟩
      rfl rfl) y

theorem dist_eq_lem_8 (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (auxDef_4567 (auxDef_7965 (i, false, j))) (auxDef_4567 (auxDef_7965 (i, true, j))) = 2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
  fin_cases i <;> simp [Fin.sum_univ_two, auxDef_4567, auxDef_7965, Real.dist_eq] <;> field_simp <;> norm_num

theorem dist_eq_lem_115 (hm : 0 < m) (a b : Bool) :
    dist (auxDef_4567 (aux_sym_161 m a b)) (auxDef_4567 (aux_sym_161 m (!a) (!b))) = 4 * √2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  cases a <;> cases b <;> simp [Fin.sum_univ_two, auxDef_4567, aux_sym_161, Real.dist_eq] <;> field_simp <;>
    norm_num <;> nlinarith

theorem log_card_le_lem_2 [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.aux_sym_254 auxDef_4567).val (aux_sym_2072 (aux_decl_205 m A B) id) := by
  have hl : aux_sym_51 (2 * m) A ≠ 0 := fun h => by
    simpa [aux_sym_51] using congrFun h fun _ => Classical.arbitrary A
  have hd : aux_decl_431 m B ≠ 0 := fun h => by
    simpa [aux_decl_431, aux_decl_662] using congrFun h fun _ _ => Classical.arbitrary B
  rw [aux_decl_205, (F.aux_sym_254 auxDef_4567).mul _ _ _ (aux_ne_zero_lem_129 hl auxDef_7965) hd, AuxStruct18.push', log_card_eq_lem_17]
  refine add_le_add ((le_of_eq ?_).trans (log_card_le_lem_8 _ _)) (le_of_eq ?_)
  · simp [F.aux_sym_8423, dist_eq_lem_8 hm]
    ring
  · have h1 := dist_eq_lem_115 hm true true
    have h2 := dist_eq_lem_115 hm true false
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    simp only [auxDef_6804, AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423, h1, h2]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem aux_lem_16274 [Nonempty Q] (D : (aux_sym_7379 → Q) → ℚ) :
    ∃ D' : (aux_sym_7379 → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : AuxStruct18 P) (y : aux_sym_7379 → P), F.val (aux_sym_2072 D' y) = F.val (aux_sym_2072 D y) := by
  by_cases hD : D = 0
  · subst hD
    refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩,
      fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q, fun P F y => ?_⟩
    rw [F.zero]
    refine le_antisymm ?_ (F.aux_sym_189 _)
    have := F.aux_sym_81 (AuxNs451.sub' (S := (fun _ => 1 : (aux_sym_7379 → Q) → ℚ))
      (T := finset_aux (A := Unit) (univ : Finset aux_sym_7379)) (fun _ _ => ()) fun x => by simp [finset_aux]) y
    rw [F.aux_sym_303] at this
    simpa using this
  · obtain ⟨q, hq, hi⟩ := aux_lem_3193 D
    have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    exact ⟨_, hi, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def aux_decl_89 (m : ℕ) (D : (aux_sym_7379 → Q) → ℚ) : (aux_sym_6503 m → Σ _ : AuxNs2966 (2 * m), aux_sym_7379 → Q) → ℚ :=
  aux_sym_3244 (X := fun (_ : AuxNs2966 (2 * m)) (_ : aux_sym_6503 m) => aux_sym_7379 → Q) fun α => push (target α) D

theorem aux_lem_16392 {D : (aux_sym_7379 → Q) → ℚ} (h : Integral D) : Integral (aux_decl_89 m D) := by
  exact Integral.aux_sym_3244 fun α => h.push (target α)

theorem aux_ne_zero_lem_213 (hm : 0 < m) {D : (aux_sym_7379 → Q) → ℚ} (h : D ≠ 0) : aux_decl_89 m D ≠ 0 := by
  have α : AuxNs2966 (2 * m) := fun _ => ⟨0, by omega⟩
  exact (AuxNs2818.aux_lem_6773 _ α).aux_sym_81.aux_sym_356 (aux_ne_zero_lem_129 h _)

theorem aux_le_lem_5089 (F : AuxStruct18 (aux_sym_6503 m)) (D : (aux_sym_7379 → Q) → ℚ) (α : AuxNs2966 (2 * m)) :
    F.val (aux_sym_2072 D (target α)) ≤ F.val (aux_sym_2072 (aux_decl_89 m D) id) := by
  exact (F.push' _ _ _).symm.trans_le (F.aux_le_lem_919 (fun α : AuxNs2966 (2 * m) => push (target α) D) id α)

theorem aux_lem_31367 (hm : 0 < m) (α : AuxNs2966 (2 * m)) (l : aux_sym_7379) :
    auxDef_4567 (target α l) = euclideanDef_4 l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  rcases l with ⟨j, _ | _⟩ <;> ext i <;> by_cases hi : i = j <;>
    simp [auxDef_4567, target, euclideanDef_4, hi, EuclideanSpace.single_apply] <;> field_simp <;> ring

end

def finsetDef_94 (m : ℕ) : Finset (aux_sym_6503 m × aux_sym_6503 m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (aux_sym_161 m a b, aux_sym_161 m (!a) (!b))}

noncomputable def distDef_15 (e : aux_sym_6503 m × aux_sym_6503 m) : ℝ := dist (auxDef_4567 e.1) (auxDef_4567 e.2)

theorem aux_lt_lem_1257 (hm : 0 < m) : ∀ e ∈ finsetDef_94 m, 0 < distDef_15 e := by
  intro e he
  simp only [finsetDef_94, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine dist_pos.2 fun h => he.1 (funext fun i => Fin.ext ?_)
  have := congrArg (fun v : AuxNs119 => v i) h
  simp [auxDef_4567, hm.ne'] at this
  exact_mod_cast this

theorem aux_nonempty_lem_30 (hm : 0 < m) : (finsetDef_94 m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => ⟨0, by omega⟩), ?_⟩
  simp only [finsetDef_94, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => by simpa [Fin.ext_iff] using congrFun h 0, fun a b h => ?_⟩
  have := congrFun (congrArg Prod.fst h) 0
  cases a <;> simp [aux_sym_161, Fin.ext_iff] at this <;> omega

theorem aux_lem_28774 (F : AuxStruct18 (aux_sym_6503 m)) {s : ℝ} (hs : 0 < s)
    (h : ∀ e ∈ finsetDef_94 m, F.d e.1 e.2 ≤ s * distDef_15 e) :
    distDef (F.aux_sym_226 s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [AuxStruct18.aux_eq_lem_10586, inv_mul_le_iff₀ hs]
  by_cases he : p = q
  · subst he
    simp [F.aux_sym_5506]
  · exact h (p, q) (by simpa [finsetDef_94, he] using hpq)

theorem aux_lem_455 (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (aux_sym_7379 → Q) → ℚ),
      (F.aux_sym_254 auxDef_4567).val (aux_sym_2072 (aux_decl_89 m D) id) ≤ F.val (aux_sym_2072 D euclideanDef_4) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.aux_sym_254 auxDef_4567).val (aux_sym_2072 (aux_sym_156 (finsetDef_94 m) distDef_15 u) id) ≤ u + c := by
  set K := ∑ v : aux_sym_6503 m, dist (auxDef_4567 (aux_sym_161 m false false)) (auxDef_4567 v)
  set L := ∑ e ∈ finsetDef_94 m, distDef_15 e
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => dist_nonneg
  have h_step_14704 : 0 ≤ L := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hS := Real.log_natCast_nonneg (Fintype.card (AuxNs2966 (2 * m)))
  have hO := Real.log_natCast_nonneg (finsetDef_94 m).card
  refine ⟨K * Real.log (Fintype.card (AuxNs2966 (2 * m))) + L + K * Real.log (finsetDef_94 m).card,
    fun F => ?_⟩
  have hg : (F.aux_sym_254 auxDef_4567).g id ≤ K :=
    ((F.aux_sym_254 auxDef_4567).sum_le_lem_365 id (aux_sym_161 m false false)).trans (le_of_eq (by simp [F.aux_sym_8423, K]))
  have h_step_25852 := mul_nonneg hK0 hO
  have h_step_46499 := mul_nonneg hK0 hS
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · have hα : ∀ α : AuxNs2966 (2 * m),
        (F.aux_sym_254 auxDef_4567).val (aux_sym_2072 (push (target α) D) id) ≤ F.val (aux_sym_2072 D euclideanDef_4) := fun α => by
      rw [AuxStruct18.push', AuxStruct18.aux_eq_lem_12958]
      simp only [Function.comp_def, id_eq, aux_lem_31367 hm]
      exact (F.aux_decl_183 (aux_sym_2072 D euclideanDef_4) _).le
    have h1 := (F.aux_sym_254 auxDef_4567).aux_le_lem_613 _ id (F.aux_sym_189 (aux_sym_2072 D euclideanDef_4)) hα
    have := mul_le_mul_of_nonneg_right hg hS
    rw [aux_decl_89]
    linarith
  · have h2 := (F.aux_sym_254 auxDef_4567).aux_le_lem_27 hu h_step_14704 (E := finsetDef_94 m) (len := distDef_15) fun e he =>
      ⟨aux_lt_lem_1257 hm e he, Finset.single_le_sum (f := distDef_15) (fun _ _ => dist_nonneg) he,
        by simp [F.aux_sym_8423, distDef_15]⟩
    have := mul_le_mul_of_nonneg_right hg hO
    linarith

end AuxNs2925

end aux_sym_4249
