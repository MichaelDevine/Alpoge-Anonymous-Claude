module

public import Proofs.Measure.MeasurePolyDet
public import Proofs.Measure.MeasureTendstoNhdsLe2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1811
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k k' : ℕ}

theorem aux_ne_lem_89 {v w : OnePoint K} (h : v ≠ w) :
    aux_sym_439 v 0 0 * aux_sym_439 w 0 1 ≠ aux_sym_439 v 0 1 * aux_sym_439 w 0 0 := by
  cases v <;> cases w <;> simp_all [aux_sym_439, eq_comm]

def aux_sym_10990 (nd : Fin k ↪ OnePoint K) (y : Fin k → aux_sym_6424 M) (R : ℕ) : AuxStruct29 M k where
  g v := aux_sym_439 (nd v)
  det v := by rw [det_eq_lem_43]; exact one_ne_zero
  aux_sym_6434 _ _ h := aux_ne_lem_89 (nd.injective.ne h)
  z v := aux_decl_664 R (y v)
  R _ := R
  int _ := aux_lem_6400 R _

theorem aux_eq_zero_lem_91 (nd : Fin k ↪ OnePoint K) (y : Fin k → aux_sym_6424 M) (R : ℕ) (v : Fin k) :
    (aux_sym_10990 nd y R).aux_sym_378 v (aux_sym_283 (nd v)) = 0 := (aux_iff_lem_201 _ _).2 rfl

theorem eq_of_matrix_det_lem_8 {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  have cross : g 0 0 * g' 0 1 = g 0 1 * g' 0 0 := by
    rcases ne_or_eq p.1 0 with h₁ | h₁
    · exact mul_right_cancel₀ h₁ (by linear_combination g' 0 1 * h - g 0 1 * h')
    · have h₂ : p.2 ≠ 0 := fun h₂ => hp (Prod.ext h₁ h₂)
      exact mul_right_cancel₀ h₂ (by linear_combination g 0 0 * h' - g' 0 0 * h)
  rw [Matrix.det_fin_two] at hg
  rcases ne_or_eq (g 0 0) 0 with h₀ | h₀
  · refine ⟨g' 0 0 / g 0 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h₀]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination cross
  · have h₁ : g 0 1 ≠ 0 := fun h₁ => hg (by simp [h₀, h₁])
    refine ⟨g' 0 1 / g 0 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -cross
    · simp [h₁]

theorem aux_injective_lem_216 (D : AuxStruct29 M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.aux_sym_378 v (aux_sym_283 (nd v)) = 0) :
    Function.Injective nd := fun v w e => by
  by_contra aux_sym_8036
  obtain ⟨c, hc⟩ := eq_of_matrix_det_lem_8 (g' := D.g w) (D.det v) (aux_ne_zero_lem_515 (nd v)) (hg v) (e ▸ hg w)
  refine D.aux_sym_6434 aux_sym_8036 ?_
  simp only [hc, Pi.smul_apply, smul_eq_mul]
  ring

theorem aux_eq_zero_lem_357 (R : ℕ) : aux_decl_664 R (0 : M.F) = 0 := (AuxNs2652.aux_sym_256.mono R.zero_le).aux_decl_664

theorem aux_le_lem_7968 (R : ℕ) {x y : M.F} (h : x ≤ y) : aux_decl_664 R x ≤ aux_decl_664 R y :=
  fun _ => aux_sym_6440.le_of_nnreal_lem_185 _ h _

theorem aux_eq_lem_7620 {M' : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom M'.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (R : ℕ) (x : M.F) :
    aux_sym_3844.aux_decl_926 φ hφ (aux_decl_664 R x) = aux_decl_664 R (aux_sym_3844.aux_decl_926 φ hφ x) := by
  rw [aux_decl_664, aux_decl_664, ← aux_sym_3844.aux_eq_lem_10418]
  rfl

variable [Infinite K]

theorem aux_eq_lem_9663 (D : AuxStruct29 M k) (D' : AuxStruct29 M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.aux_sym_378 v (aux_sym_283 (nd v)) = 0) (hg' : ∀ v, D'.aux_sym_378 (e v) (aux_sym_283 (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.aux_sym_228.aux_sym_347 (c • p) = D.aux_sym_228.aux_sym_347 p := by
  simpa using sum_eq_lem_482 D D' e 0 (fun v => eq_of_matrix_det_lem_8 (D.det v) (aux_ne_zero_lem_515 _) (hg v) (hg' v))
    (fun v => by simp [hz]) h0 p c hc

def auxDef_7108 (nd : Fin k ↪ OnePoint K) (y : Fin k → aux_sym_6424 M) (R : ℕ) (s : OnePoint K) : aux_sym_6424 M := (aux_sym_10990 nd y R).aux_sym_228.aux_sym_347 (aux_sym_283 s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → aux_sym_6424 M) (R R' : ℕ) (s : OnePoint K)

theorem aux_eq_lem_12281 (D : AuxStruct29 M k) (hg : ∀ v, D.aux_sym_378 v (aux_sym_283 (nd v)) = 0) (hz : ∀ v, D.z v = aux_decl_664 R (y v)) :
    D.aux_sym_228.aux_sym_347 (aux_sym_283 s) = auxDef_7108 nd y R s := by
  simpa [auxDef_7108] using aux_eq_lem_9663 (aux_sym_10990 nd y R) D (.refl _) (aux_eq_zero_lem_91 nd y R) hg hz (fun w hw => (hw ⟨w, rfl⟩).elim)
    (aux_sym_283 s) one_ne_zero

theorem aux_eq_lem_15247 {aux_sym_3183 : Fin k' ↪ OnePoint K} {y' : Fin k' → aux_sym_6424 M} (e : Fin k ↪ Fin k') (hn : ∀ v, aux_sym_3183 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : auxDef_7108 aux_sym_3183 y' R s = auxDef_7108 nd y R s := by
  simpa [auxDef_7108] using aux_eq_lem_9663 (aux_sym_10990 nd y R) (aux_sym_10990 aux_sym_3183 y' R) e (aux_eq_zero_lem_91 nd y R)
    (fun v => hn v ▸ aux_eq_zero_lem_91 aux_sym_3183 y' R (e v))
    (fun v => congrArg (aux_decl_664 R) (hy v)) (fun w hw => (congrArg (aux_decl_664 R) (h0 w hw)).trans (aux_eq_zero_lem_357 R))
    (aux_sym_283 s) one_ne_zero

theorem dist_sum_le_lem_10 : dist (auxDef_7108 nd y R s) (auxDef_7108 nd y' R' s) ≤ ∑ v, dist (aux_decl_664 R (y v)) (aux_decl_664 R' (y' v)) :=
  dist_sum_le_lem_20 (aux_sym_10990 nd y R) (aux_sym_10990 nd y' R') rfl _ (aux_ne_zero_lem_515 s)

theorem sum_le_lem_376 (u : aux_sym_6424 M) : ∑ v, aux_sym_6129 (aux_decl_664 R (y v)) u ≤ aux_sym_6129 (auxDef_7108 nd y R s) u :=
  aux_sym_233 (aux_sym_10990 nd y R) _ (aux_ne_zero_lem_515 s) u

theorem sum_eq_lem_110 : (auxDef_7108 nd y R s).aux_sym_181 = ∑ v, (aux_decl_664 R (y v)).aux_sym_181 := (aux_sym_10990 nd y R).sum_eq_lem_765 (aux_ne_zero_lem_515 s)

theorem aux_eq_lem_5141 (s' : OnePoint K) (a : ℝ) : val ((auxDef_7108 nd y R s).step a) = val ((auxDef_7108 nd y R s').step a) :=
  (AuxNs4727.aux_sym_5305 _ (aux_ne_zero_lem_515 s)).trans (AuxNs4727.aux_sym_5305 _ (aux_ne_zero_lem_515 s')).symm

theorem aux_le_lem_4426 (h : ∀ v, y v ≤ y' v) : auxDef_7108 nd y R s ≤ auxDef_7108 nd y' R s := fun a =>
  AuxNs4727.aux_le_lem_53 (aux_le_lem_5152 (aux_sym_10990 nd y R) (aux_sym_10990 nd y' R) rfl (fun v => aux_le_lem_7968 R (h v)) a) _

theorem sum_eq_lem_53 (q : Fin k → ℤ) (h : ∀ v, aux_decl_664 R' (y' v) = (aux_decl_664 R (y v)).aux_sym_366 (q v)) :
    auxDef_7108 nd y' R' s = (auxDef_7108 nd y R s).aux_sym_366 (∑ v, q v : ℤ) := by
  simpa [auxDef_7108] using sum_eq_lem_482 (aux_sym_10990 nd y R) (aux_sym_10990 nd y' R') (.refl _) q (fun v => ⟨1, (one_smul _ _).symm⟩) h
    (fun w hw => (hw ⟨w, rfl⟩).elim) (aux_sym_283 s) 1 one_ne_zero

theorem aux_eq_lem_12128 {M' : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom M'.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) :
    auxDef_7108 nd (fun v => aux_sym_3844.aux_decl_926 φ hφ (y v)) R s = aux_sym_3844.aux_decl_926 φ hφ (auxDef_7108 nd y R s) :=
  aux_eq_lem_1171 φ hφ (aux_sym_10990 nd y R) (aux_sym_10990 nd _ R) rfl (fun v => (aux_eq_lem_7620 φ hφ R (y v)).symm) _

theorem aux_eq_lem_7169 (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → aux_sym_6424 M) :
    auxDef_7108 nd y R s = aux_decl_664 R (y 0) ⊞₂ aux_decl_664 R (y 1) := aux_eq_lem_5318 (aux_sym_10990 nd y R) _ (aux_ne_zero_lem_515 s)

theorem aux_eq_lem_14503 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → aux_sym_6424 M) : auxDef_7108 nd y R s = aux_decl_664 R (y 0) :=
  aux_eq_lem_13103 (aux_sym_10990 nd y R) _ (aux_ne_zero_lem_515 s)

theorem aux_eq_zero_lem_465 (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → aux_sym_6424 M) : auxDef_7108 nd y R s = 0 :=
  aux_eq_zero_lem_1907 (aux_sym_10990 nd y R) _ (aux_ne_zero_lem_515 s)

omit [Infinite K] in
def move (D : AuxStruct29 M k) (γ : GL (Fin 2) K) : AuxStruct29 M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  aux_sym_6434 v w h e := by
    have hγ := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hγ
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    exact D.aux_sym_6434 h (mul_right_cancel₀ hγ (by linear_combination e))
  z := D.z
  R := D.R
  int := D.int

theorem aux_eq_lem_4303 [DecidableEq K] (γ : GL (Fin 2) K) {aux_sym_3183 : Fin k ↪ OnePoint K} (h : ∀ v, aux_sym_3183 v = γ • nd v) :
    auxDef_7108 aux_sym_3183 y R (γ • s) = auxDef_7108 nd y R s := by
  rw [← aux_eq_lem_12281 nd y R s (move (aux_sym_10990 aux_sym_3183 y R) γ) (fun v => ?_) fun _ => rfl,
    eq_of_matrix_det_lem_36 (aux_sym_10990 aux_sym_3183 y R) (move (aux_sym_10990 aux_sym_3183 y R) γ) γ γ.det_ne_zero (fun _ => rfl) rfl]
  · obtain ⟨c, hc, e⟩ := aux_sym_2531 γ s
    rw [e]
    exact (aux_eq_lem_9663 _ _ (.refl _) (aux_eq_zero_lem_91 aux_sym_3183 y R) (aux_eq_zero_lem_91 aux_sym_3183 y R) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) _ hc).symm
  · obtain ⟨c, -, e⟩ := aux_sym_2531 γ (nd v)
    have h₀ := aux_eq_zero_lem_91 aux_sym_3183 y R v
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    rw [← h] at h₁ h₂
    simp only [AuxStruct29.aux_sym_378, move, Matrix.mul_apply, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at h₀ h₁ h₂ ⊢
    linear_combination (aux_sym_10990 aux_sym_3183 y R).g v 0 0 * h₁ + (aux_sym_10990 aux_sym_3183 y R).g v 0 1 * h₂ + c * h₀

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem aux_eq_lem_2871 (e : ℕ) (a : K) : (AuxNs1460.aux_decl_111 K p).up e (a : OnePoint K) = (a ^ p ^ e : K) :=
  congrArg _ (iterate_frobenius p e a)

theorem nnreal_eq_lem_31 (e : ℕ) {aux_sym_3183 : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (AuxNs1460.aux_decl_111 K p).up e (aux_sym_3183 v))
    (hz : ∀ v, aux_decl_664 R' (y' v) = (p : ℝ≥0) ^ e • aux_decl_664 R (y v)) :
    auxDef_7108 aux_sym_3183 y' R' s = (p : ℝ≥0) ^ e • auxDef_7108 nd y R ((AuxNs1460.aux_decl_111 K p).up e s) := by
  have ne : (0 : K) ^ p ^ e = 0 := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have aux_sym_2202 : aux_sym_283 ((AuxNs1460.aux_decl_111 K p).up e s) = ((aux_sym_283 s).1 ^ p ^ e, (aux_sym_283 s).2 ^ p ^ e) := by
    cases s with
    | infty => simp [aux_sym_283, AuxNs1460.up, ne]
    | coe a => simp [aux_eq_lem_2871, aux_sym_283]
  rw [auxDef_7108, auxDef_7108, aux_sym_2202]
  refine aux_decl_111 p e (aux_sym_10990 nd y R) (aux_sym_10990 aux_sym_3183 y' R') _ (aux_ne_zero_lem_515 s) (fun v a => ?_) hz
  simp only [aux_sym_10990, h]
  cases aux_sym_3183 v with
  | infty => fin_cases a <;> simp [aux_sym_439, AuxNs1460.up, ne]
  | coe b => fin_cases a <;> simp [aux_eq_lem_2871, aux_sym_439, ← iterateFrobenius_def]

end aux_sym_4249.aux_sym_1256.AuxNs1811
