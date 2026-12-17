module

public import Proofs.Topology.EventuallyFilterLogLe
public import Proofs.Topology.TendstoEventuallyFilter

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs1051

noncomputable def euclideanDef_4 (l : aux_sym_7379) : AuxNs119 := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace AuxNs2925

variable {m : ℕ}

def auxDef_5503 (m : ℕ) (e b : Bool) : aux_sym_6503 m := aux_sym_161 m (!b) (e != b)

def aux_decl_431 (m : ℕ) (A : Type) [DecidableEq A] : (aux_sym_6503 m → Bool → A) → ℚ := aux_decl_662 (auxDef_5503 m) fun _ => A

def aux_decl_205 (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] : (aux_sym_6503 m → (aux_sym_340 (2 * m) → A) × (Bool → B)) → ℚ :=
  aux_sym_6806 (push auxDef_7965 (aux_sym_51 (2 * m) A)) (aux_decl_431 m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem log_card_eq_lem_17 [Nonempty A] (F : AuxStruct18 (aux_sym_6503 m)) :
    F.val (aux_sym_2072 (aux_decl_431 m A) id) = auxDef_6804 F.d * Real.log (Fintype.card A) := by
  rw [aux_decl_431, F.aux_decl_662]
  simp only [Fintype.sum_bool, auxDef_5503, auxDef_6804, id]
  simp only [Bool.not_false, Bool.not_true, Bool.bne_false, bne_self_eq_false, Bool.bne_true]
  ring

theorem log_card_le_lem_8 [Nonempty A] {g : ℕ} (F : AuxStruct18 P) (y : aux_sym_340 g → P) :
    ∑ e : Fin 2 × Fin g, F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (aux_sym_2072 (aux_sym_51 g A) y) := by
  rw [← F.aux_decl_662 (fun (e : Fin 2 × Fin g) b => ((e.1, b, e.2) : aux_sym_340 g)) (fun _ => A) y]
  refine F.aux_sym_81 (AuxNs451.sub' (fun e z => z (e.1, e.2.2)) fun z => ?_) y
  simp only [aux_decl_662, aux_sym_51, Prod.forall]
  exact if_congr (forall₂_congr fun _ _ => eq_comm) rfl rfl

theorem dist_eq_lem_8 (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (auxDef_4567 (auxDef_7965 (i, false, j))) (auxDef_4567 (auxDef_7965 (i, true, j))) = 2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  fin_cases i <;> simp [auxDef_4567, auxDef_7965, Real.dist_eq] <;> field_simp <;> ring

theorem dist_eq_lem_115 (hm : 0 < m) (a b : Bool) :
    dist (auxDef_4567 (aux_sym_161 m a b)) (auxDef_4567 (aux_sym_161 m (!a) (!b))) = 4 * √2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have : 4 * √2 * (4 * √2) = 32 := by nlinarith
  rw [this]
  cases a <;> cases b <;> simp [auxDef_4567, aux_sym_161, Real.dist_eq, mul_div_assoc, div_self hm'] <;> norm_num

theorem log_card_le_lem_2 [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.aux_sym_254 auxDef_4567).val (aux_sym_2072 (aux_decl_205 m A B) id) := by
  have h1 : aux_sym_51 (2 * m) A ≠ 0 := fun h => by
    simpa [aux_sym_51] using congrFun h fun _ => Classical.arbitrary A
  have h2 : aux_decl_431 m B ≠ 0 := fun h => by
    simpa [aux_decl_431, aux_decl_662] using congrFun h fun _ _ => Classical.arbitrary B
  rw [aux_decl_205, AuxStruct18.mul _ _ _ _ (aux_ne_zero_lem_129 h1 _) h2, log_card_eq_lem_17, AuxStruct18.push']
  refine add_le_add (le_trans (le_of_eq ?_) (log_card_le_lem_8 _ _)) (le_of_eq ?_)
  · simp only [AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423, Function.comp, id, dist_eq_lem_8 hm]
    simp
    ring
  · have h3 := dist_eq_lem_115 hm true true
    have h4 := dist_eq_lem_115 hm true false
    simp only [Bool.not_true, Bool.not_false] at h3 h4
    simp only [auxDef_6804, AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423, h3, h4]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem aux_lem_16274 [Nonempty Q] (D : (aux_sym_7379 → Q) → ℚ) : ∃ D' : (aux_sym_7379 → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : AuxStruct18 P) (y : aux_sym_7379 → P), F.val (aux_sym_2072 D' y) = F.val (aux_sym_2072 D y) := by
  by_cases hD : D = 0
  · refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩, fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q,
      fun P F y => ?_⟩
    rw [hD, F.zero]
    refine le_antisymm ?_ (F.aux_sym_189 _)
    have h := F.aux_sym_81 (S := fun _ : aux_sym_7379 → Q => 1) (T := finset_aux (A := Unit) univ)
      (AuxNs451.sub' (fun _ _ => ()) fun _ => by simp [finset_aux]) y
    simpa [F.aux_sym_303] using h
  · obtain ⟨q, hq, hint⟩ := aux_lem_3193 D
    have hq' : (q : ℚ) ≠ 0 := by positivity
    exact ⟨_, hint, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def aux_decl_89 (m : ℕ) (D : (aux_sym_7379 → Q) → ℚ) : (aux_sym_6503 m → Σ _ : AuxNs2966 (2 * m), aux_sym_7379 → Q) → ℚ :=
  aux_sym_3244 (X := fun (_ : AuxNs2966 (2 * m)) (_ : aux_sym_6503 m) => aux_sym_7379 → Q) fun α => push (target α) D

theorem aux_lem_16392 {D : (aux_sym_7379 → Q) → ℚ} (h : Integral D) : Integral (aux_decl_89 m D) :=
  Integral.aux_sym_3244 fun _ => h.push _

theorem aux_ne_zero_lem_213 (hm : 0 < m) {D : (aux_sym_7379 → Q) → ℚ} (h : D ≠ 0) : aux_decl_89 m D ≠ 0 :=
  (AuxNs2818.aux_lem_6773 _ fun _ => ⟨0, by omega⟩).aux_sym_81.aux_sym_356 (aux_ne_zero_lem_129 h _)

theorem aux_le_lem_5089 (F : AuxStruct18 (aux_sym_6503 m)) (D : (aux_sym_7379 → Q) → ℚ) (α : AuxNs2966 (2 * m)) :
    F.val (aux_sym_2072 D (target α)) ≤ F.val (aux_sym_2072 (aux_decl_89 m D) id) := by
  refine le_trans (le_of_eq ?_) (F.aux_le_lem_919 _ id α)
  rw [F.push']
  rfl

theorem aux_lem_31367 (hm : 0 < m) (α : AuxNs2966 (2 * m)) (l : aux_sym_7379) :
    auxDef_4567 (target α l) = euclideanDef_4 l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i
  obtain ⟨i', b⟩ := l
  by_cases h : i = i'
  · subst h
    cases b <;> simp [auxDef_4567, target, euclideanDef_4] <;> field_simp <;> ring
  · simp [auxDef_4567, target, euclideanDef_4, h]
    field_simp
    ring

end

def finsetDef_94 (m : ℕ) : Finset (aux_sym_6503 m × aux_sym_6503 m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (aux_sym_161 m a b, aux_sym_161 m (!a) (!b))}

noncomputable def distDef_15 (e : aux_sym_6503 m × aux_sym_6503 m) : ℝ := dist (auxDef_4567 e.1) (auxDef_4567 e.2)

theorem aux_lt_lem_1257 (hm : 0 < m) : ∀ e ∈ finsetDef_94 m, 0 < distDef_15 e := by
  intro e he
  refine dist_pos.2 fun h => (mem_filter.1 he).2.1 (funext fun i => Fin.ext ?_)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have : (e.1 i : ℝ) / m - 2 = (e.2 i : ℝ) / m - 2 := congrArg (fun p : AuxNs119 => p i) h
  exact_mod_cast (div_left_inj' hm').1 (sub_left_injective this)

theorem aux_nonempty_lem_30 (hm : 0 < m) : (finsetDef_94 m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => 0), mem_filter.2 ⟨mem_univ _, fun h => ?_, fun a b h => ?_⟩⟩
  · simpa using congrArg Fin.val (congrFun h 0)
  · have := congrArg Fin.val (congrFun (congrArg Prod.fst h) 0)
    cases a <;> simp [aux_sym_161] at this
    omega

theorem aux_lem_28774 (F : AuxStruct18 (aux_sym_6503 m)) {s : ℝ} (hs : 0 < s) (h : ∀ e ∈ finsetDef_94 m, F.d e.1 e.2 ≤ s * distDef_15 e) :
    distDef (F.aux_sym_226 s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [AuxStruct18.aux_eq_lem_10586, inv_mul_le_iff₀ hs]
  by_cases hp : p = q
  · rw [hp, F.aux_sym_5506, dist_self, mul_zero]
  · exact h (p, q) (mem_filter.2 ⟨mem_univ _, hp, hpq⟩)

theorem aux_lem_455 (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (aux_sym_7379 → Q) → ℚ),
      (F.aux_sym_254 auxDef_4567).val (aux_sym_2072 (aux_decl_89 m D) id) ≤ F.val (aux_sym_2072 D euclideanDef_4) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.aux_sym_254 auxDef_4567).val (aux_sym_2072 (aux_sym_156 (finsetDef_94 m) distDef_15 u) id) ≤ u + c := by
  set G : ℝ := ∑ v : aux_sym_6503 m, dist (auxDef_4567 (0 : aux_sym_6503 m)) (auxDef_4567 v)
  set L : ℝ := ∑ e : aux_sym_6503 m × aux_sym_6503 m, distDef_15 e
  have hG : 0 ≤ G := sum_nonneg fun _ _ => dist_nonneg
  have hL : 0 ≤ L := sum_nonneg fun _ _ => dist_nonneg
  have h1 : 0 ≤ Real.log (Fintype.card (AuxNs2966 (2 * m))) := Real.log_natCast_nonneg _
  have h2 : 0 ≤ Real.log #(finsetDef_94 m) := Real.log_natCast_nonneg _
  refine ⟨G * Real.log (Fintype.card (AuxNs2966 (2 * m))) + (L + G * Real.log #(finsetDef_94 m)), fun F => ?_⟩
  have hg : (F.aux_sym_254 auxDef_4567).g (id : aux_sym_6503 m → aux_sym_6503 m) ≤ G := by
    simpa [F.aux_sym_8423] using (F.aux_sym_254 auxDef_4567).sum_le_lem_365 (id : aux_sym_6503 m → aux_sym_6503 m) 0
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · refine ((F.aux_sym_254 auxDef_4567).aux_le_lem_613 _ id (F.aux_sym_189 (aux_sym_2072 D euclideanDef_4)) fun α => le_of_eq ?_).trans ?_
    · rw [AuxStruct18.push', AuxStruct18.aux_eq_lem_12958,
        ← F.aux_decl_183 (aux_sym_2072 D euclideanDef_4) (WithLp.toLp 2 fun i => (α i : ℝ) / m - 1)]
      congr 2
      exact funext fun l => aux_lem_31367 hm α l
    · have := mul_le_mul_of_nonneg_right hg h1
      have := mul_nonneg hG h2
      linarith
  · refine ((F.aux_sym_254 auxDef_4567).aux_le_lem_27 hu hL fun e he => ⟨aux_lt_lem_1257 hm e he, ?_, ?_⟩).trans ?_
    · exact single_le_sum (f := distDef_15) (fun _ _ => dist_nonneg) (mem_univ e)
    · rw [AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423]
      rfl
    · have := mul_le_mul_of_nonneg_right hg h2
      have := mul_nonneg hG h1
      linarith

end AuxNs2925

end aux_sym_4249
