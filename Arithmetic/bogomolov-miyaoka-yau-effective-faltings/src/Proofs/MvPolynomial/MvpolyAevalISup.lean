import Proofs.MvPolynomial.MvpolyAeval4

noncomputable section

namespace aux_sym_5167.AuxNs436.AuxNs2523

open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxStruct29

variable {ι κ μ ν F : Type} [Field F] (D : AuxStruct29 ι κ μ ν F)

def aux_sym_352 (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) : D.T := ⟨.inl (a, b), by simp [aux_sym_373, den, ha, hb]⟩

def aux_sym_198 (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) : D.T :=
  ⟨.inr (.inl ((j, k), b)), by simp [aux_sym_373, den, hk, hb]⟩

theorem aux_eq_lem_15050 (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) : D.x (D.aux_sym_352 a b ha hb) = D.y a / D.y b := by
  simp [x, aux_sym_352, aux_sym_373, den]

theorem aeval_eq_lem_145 (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) :
    D.x (D.aux_sym_198 j k b hk hb) = aeval D.y (D.p j k) / D.y b ^ D.e j := by
  simp [x, aux_sym_198, aux_sym_373, den]

section Fin

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  (hom : ∀ c, (D.aux_sym_373 c).IsHomogeneous (D.aux_sym_377 c) ∧ (D.den c).IsHomogeneous (D.aux_sym_377 c)) {g : ℕ}
  (V : D.T → F) (hV : auxDef_10386 g D.x V) (hrel : ∀ l, aux_sym_388 g (D.rel l))
include hom hV hrel

theorem aux_eq_lem_4637 (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) :
    V (D.aux_sym_352 a b ha hb) = (D.v V a * D.y b - D.y a * D.v V b) / D.y b ^ 2 := by
  have h := D.aux_decl_207 hom V hV hrel (D.aux_sym_352 a b ha hb)
  rw [show (D.aux_sym_352 a b ha hb).1 = .inl (a, b) from rfl, show D.aux_sym_373 (.inl (a, b)) = X a from rfl,
    show D.den (.inl (a, b)) = X b from rfl, aux_eq_lem_12785, aux_eq_lem_12785, aeval_X, aeval_X] at h
  exact h

theorem aeval_lem_36 (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) :
    V (D.aux_sym_198 j k b hk hb) / D.x (D.aux_sym_198 j k b hk hb) =
      aux_decl_308 D.y (D.v V) (D.p j k) / aeval D.y (D.p j k) - D.e j * D.v V b / D.y b := by
  have h := D.aux_decl_207 hom V hV hrel (D.aux_sym_198 j k b hk hb)
  rw [show (D.aux_sym_198 j k b hk hb).1 = .inr (.inl ((j, k), b)) from rfl,
    show D.aux_sym_373 (.inr (.inl ((j, k), b))) = D.p j k from rfl,
    show D.den (.inr (.inl ((j, k), b))) = X b ^ D.e j from rfl, map_pow, aeval_X] at h
  have hd := aux_eq_lem_12702 D.y (D.v V) b (D.e j)
  rw [eq_div_of_mul_eq hb hd] at h
  rw [D.aeval_eq_lem_145, h]
  field_simp

theorem aux_eq_zero_lem_616 : D.aux_decl_88 V D.b₀ = 0 := by
  have h := D.aux_eq_lem_4637 hom V hV hrel D.b₀ D.b₀ D.hb₀ D.hb₀
  rw [D.aux_eq_lem_10385 V _ D.hb₀]
  have e : D.aux_sym_177 D.b₀ D.hb₀ = D.aux_sym_352 D.b₀ D.b₀ D.hb₀ D.hb₀ := rfl
  rw [e, h]
  ring

theorem aux_sym_357 (aux_sym_8036 : ∃ a, D.aux_decl_88 V a ≠ 0) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) (w : AbsoluteValue F ℝ)
    (b : ι) (k : κ → μ) (hb : ∀ a, w (D.y a) ≤ w (D.y b))
    (hk : ∀ j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k j)))) :
    ∃ l : D.T, 0 < w (V l / D.x l) ∧
      ((auxDef_8234 w D.y (D.v V) b (fun j => D.p j (k j)) D.e = w (V l / D.x l) * w (D.x l) ∧ w (D.x l) ≤ 1) ∨
        (∃ j, l.1 = .inr (.inl ((j, k j), b)) ∧
          auxDef_8234 w D.y (D.v V) b (fun j => D.p j (k j)) D.e = w (V l / D.x l))) := by
  have hyb : D.y b ≠ 0 := fun h => by
    have h1 := hb D.b₀
    rw [h, map_zero] at h1
    exact absurd (w.pos D.hb₀) (not_lt.mpr h1)
  haveI : Nonempty ι := ⟨b⟩
  set S1 : ι → F := fun a => (D.v V a * D.y b - D.y a * D.v V b) / D.y b ^ 2 with hS1
  set aux_sym_7370 : κ → F := fun j => aux_decl_308 D.y (D.v V) (D.p j (k j)) / aeval D.y (D.p j (k j)) - D.e j * D.v V b / D.y b
    with hS2
  have hsize : auxDef_8234 w D.y (D.v V) b (fun j => D.p j (k j)) D.e = max (⨆ a, w (S1 a)) (⨆ j, w (aux_sym_7370 j)) := rfl
  have aux_sym_10642 : D.v V D.b₀ = 0 := by
    show D.y D.b₀ * D.aux_decl_88 V D.b₀ = 0
    rw [D.aux_eq_zero_lem_616 hom V hV hrel, mul_zero]
  have h_step_27208 : ∀ a, D.y a = 0 → D.v V a = 0 := fun a h => by
    show D.y D.b₀ * D.aux_decl_88 V a = 0
    rw [D.aux_eq_zero_lem_1248 V a h, mul_zero]
  obtain ⟨a₁, ha₁⟩ : ∃ a, S1 a ≠ 0 := by
    by_contra aux_sym_3246
    push_neg at aux_sym_3246
    obtain ⟨a, ha⟩ := aux_sym_8036
    have key : ∀ a, D.v V a * D.y b - D.y a * D.v V b = 0 := fun a => by
      have h := aux_sym_3246 a
      simp only [hS1] at h
      exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hyb)
    have aux_sym_1352 := key D.b₀
    have hvb : D.y D.b₀ * D.v V b = 0 := by linear_combination -aux_sym_1352 + D.y b * aux_sym_10642
    have h_step_36569 : D.v V b = 0 := (mul_eq_zero.mp hvb).resolve_left D.hb₀
    have aux_sym_5702 := key a
    have hva : D.v V a * D.y b = 0 := by linear_combination aux_sym_5702 + D.y a * h_step_36569
    have h_step_30672 : D.y D.b₀ * D.aux_decl_88 V a = 0 := (mul_eq_zero.mp hva).resolve_right hyb
    exact ha ((mul_eq_zero.mp h_step_30672).resolve_left D.hb₀)
  have hA : 0 < ⨆ a, w (S1 a) :=
    (w.pos ha₁).trans_le (le_ciSup (f := fun a => w (S1 a)) (Finite.bddAbove_range _) a₁)
  rcases le_total (⨆ j, w (aux_sym_7370 j)) (⨆ a, w (S1 a)) with hle | hle
  · obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a => w (S1 a))
    have h_step_49188 : S1 a ≠ 0 := fun h => by
      simp only [h, map_zero] at ha
      exact absurd hA (not_lt.mpr ha.ge)
    have hya : D.y a ≠ 0 := fun h => h_step_49188 (by simp only [hS1, h, h_step_27208 a h]; ring)
    have hVl : V (D.aux_sym_352 a b hya hyb) = S1 a := D.aux_eq_lem_4637 hom V hV hrel a b hya hyb
    have hVx : V (D.aux_sym_352 a b hya hyb) = V (D.aux_sym_352 a b hya hyb) / D.x (D.aux_sym_352 a b hya hyb) *
        D.x (D.aux_sym_352 a b hya hyb) := (div_mul_cancel₀ _ (D.aux_ne_zero_lem_23 _)).symm
    have hV0 : V (D.aux_sym_352 a b hya hyb) ≠ 0 := by rw [hVl]; exact h_step_49188
    refine ⟨D.aux_sym_352 a b hya hyb, w.pos (div_ne_zero hV0 (D.aux_ne_zero_lem_23 _)), Or.inl ⟨?_, ?_⟩⟩
    · rw [hsize, max_eq_left hle, ← ha, ← map_mul, ← hVx, hVl]
    · rw [D.aux_eq_lem_15050, map_div₀]
      exact (div_le_one (w.pos hyb)).mpr (hb a)
  · rcases isEmpty_or_nonempty κ with hκ | hκ
    · rw [Real.iSup_of_isEmpty (fun j => w (aux_sym_7370 j))] at hle
      exact absurd hA (not_lt.mpr hle)
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => w (aux_sym_7370 j))
    have hpj : aeval D.y (D.p j (k j)) ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ := hD j
      intro h
      have h1 := hk j k₀
      rw [h, map_zero] at h1
      exact absurd (w.pos hk₀) (not_lt.mpr h1)
    have hr : V (D.aux_sym_198 j (k j) b hpj hyb) / D.x (D.aux_sym_198 j (k j) b hpj hyb) = aux_sym_7370 j :=
      D.aeval_lem_36 hom V hV hrel j (k j) b hpj hyb
    have hB : 0 < ⨆ j, w (aux_sym_7370 j) := hA.trans_le hle
    refine ⟨D.aux_sym_198 j (k j) b hpj hyb, ?_, Or.inr ⟨j, rfl, ?_⟩⟩
    · rw [hr, hj]
      exact hB
    · rw [hsize, max_eq_right hle, ← hj, hr]

end Fin

end AuxStruct29

end aux_sym_5167.AuxNs436.AuxNs2523
