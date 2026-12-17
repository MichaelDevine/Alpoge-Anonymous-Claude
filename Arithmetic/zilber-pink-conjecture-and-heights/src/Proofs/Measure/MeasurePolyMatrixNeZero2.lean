module
public import Proofs.Measure.MeasurePolyDet3
public import Proofs.Measure.MeasureTendstoEventuallyLe9

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1811
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k k' : ℕ}

private theorem aux_ne_zero_lem_515 (s : OnePoint K) : aux_sym_283 s ≠ 0 := by
  cases s <;> simp [aux_sym_283, Prod.ext_iff]

private theorem aux_eq_zero_lem_1200 (s : OnePoint K) : aux_sym_439 s 0 0 * (aux_sym_283 s).1 + aux_sym_439 s 0 1 * (aux_sym_283 s).2 = 0 := by
  cases s <;> simp [aux_sym_439, aux_sym_283]

theorem aux_ne_lem_89 {v w : OnePoint K} (h : v ≠ w) :
    aux_sym_439 v 0 0 * aux_sym_439 w 0 1 ≠ aux_sym_439 v 0 1 * aux_sym_439 w 0 0 := by
  cases v <;> cases w <;> simp_all [aux_sym_439, eq_comm]

def aux_sym_10990 (nd : Fin k ↪ OnePoint K) (y : Fin k → aux_sym_6424 M) (R : ℕ) : AuxStruct29 M k where
  g v := aux_sym_439 (nd v)
  det v := by cases nd v <;> simp [aux_sym_439, Matrix.det_fin_two]
  aux_sym_6434 _ _ h := aux_ne_lem_89 (nd.injective.ne h)
  z v := aux_decl_664 R (y v)
  R _ := R
  int _ := aux_lem_6400 _ _

theorem aux_eq_zero_lem_91 (nd : Fin k ↪ OnePoint K) (y : Fin k → aux_sym_6424 M) (R : ℕ) (v : Fin k) :
    (aux_sym_10990 nd y R).aux_sym_378 v (aux_sym_283 (nd v)) = 0 := aux_eq_zero_lem_1200 (nd v)

theorem eq_of_matrix_det_lem_8 {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  obtain ⟨p₁, p₂⟩ := p
  simp only at h h'
  rw [Matrix.det_fin_two] at hg
  have hx : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 = 0 := by
    by_contra hx
    refine hp (Prod.mk_eq_zero.2 ⟨mul_left_cancel₀ hx ?_, mul_left_cancel₀ hx ?_⟩)
    · linear_combination g' 0 1 * h - g 0 1 * h'
    · linear_combination g 0 0 * h' - g' 0 0 * h
  refine ⟨(g' 0 0 * g 1 1 - g' 0 1 * g 1 0) / (g 0 0 * g 1 1 - g 0 1 * g 1 0), funext fun j => ?_⟩
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff hg]
  · linear_combination g 1 0 * hx
  · linear_combination g 1 1 * hx

theorem aux_injective_lem_216 (D : AuxStruct29 M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.aux_sym_378 v (aux_sym_283 (nd v)) = 0) :
    Function.Injective nd := by
  refine fun v w hvw => by_contra fun aux_sym_8036 => ?_
  obtain ⟨c, hc⟩ := eq_of_matrix_det_lem_8 (D.det v) (aux_ne_zero_lem_515 (nd w)) (hvw ▸ hg v) (hg w)
  apply D.aux_sym_6434 aux_sym_8036
  simp [congrFun hc 0, congrFun hc 1]
  ring

theorem aux_eq_zero_lem_357 (R : ℕ) : aux_decl_664 R (0 : M.F) = 0 := (AuxNs2652.aux_sym_256.mono (Nat.zero_le R)).aux_decl_664

theorem aux_le_lem_7968 (R : ℕ) {x y : M.F} (h : x ≤ y) : aux_decl_664 R x ≤ aux_decl_664 R y := fun a => by
  simp only [aux_decl_664, aux_sym_6440.aux_eq_lem_12189]
  exact aux_sym_6440.le_of_nnreal_lem_185 _ h _

theorem aux_eq_lem_7620 {M' : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom M'.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (R : ℕ) (x : M.F) :
    aux_sym_3844.aux_decl_926 φ hφ (aux_decl_664 R x) = aux_decl_664 R (aux_sym_3844.aux_decl_926 φ hφ x) := by
  rw [aux_decl_664, aux_decl_664, ← aux_sym_3844.aux_eq_lem_10418]
  exact aux_sym_6440.ext (funext fun a => rfl)

variable [Infinite K]

theorem aux_eq_lem_9663 (D : AuxStruct29 M k) (D' : AuxStruct29 M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.aux_sym_378 v (aux_sym_283 (nd v)) = 0) (hg' : ∀ v, D'.aux_sym_378 (e v) (aux_sym_283 (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.aux_sym_228.aux_sym_347 (c • p) = D.aux_sym_228.aux_sym_347 p := by
  simpa using sum_eq_lem_482 D D' e (fun _ => 0)
    (fun v => eq_of_matrix_det_lem_8 (D.det v) (aux_ne_zero_lem_515 (nd v)) (hg v) (hg' v)) (fun v => by simp [hz v]) h0 p c hc

def auxDef_7108 (nd : Fin k ↪ OnePoint K) (y : Fin k → aux_sym_6424 M) (R : ℕ) (s : OnePoint K) : aux_sym_6424 M := (aux_sym_10990 nd y R).aux_sym_228.aux_sym_347 (aux_sym_283 s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → aux_sym_6424 M) (R R' : ℕ) (s : OnePoint K)

theorem aux_eq_lem_12281 (D : AuxStruct29 M k) (hg : ∀ v, D.aux_sym_378 v (aux_sym_283 (nd v)) = 0) (hz : ∀ v, D.z v = aux_decl_664 R (y v)) :
    D.aux_sym_228.aux_sym_347 (aux_sym_283 s) = auxDef_7108 nd y R s := by
  simpa [auxDef_7108] using aux_eq_lem_9663 (aux_sym_10990 nd y R) D (.refl _) (aux_eq_zero_lem_91 nd y R) hg hz
    (fun w hw => absurd ⟨w, rfl⟩ hw) (aux_sym_283 s) one_ne_zero

theorem aux_eq_lem_15247 {aux_sym_3183 : Fin k' ↪ OnePoint K} {y' : Fin k' → aux_sym_6424 M} (e : Fin k ↪ Fin k') (hn : ∀ v, aux_sym_3183 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : auxDef_7108 aux_sym_3183 y' R s = auxDef_7108 nd y R s := by
  simpa [auxDef_7108] using aux_eq_lem_9663 (aux_sym_10990 nd y R) (aux_sym_10990 aux_sym_3183 y' R) e (aux_eq_zero_lem_91 nd y R)
    (fun v => hn v ▸ aux_eq_zero_lem_91 aux_sym_3183 y' R (e v)) (fun v => congrArg (aux_decl_664 R) (hy v))
    (fun w hw => (congrArg (aux_decl_664 R) (h0 w hw)).trans (aux_eq_zero_lem_357 R)) (aux_sym_283 s) one_ne_zero

theorem dist_sum_le_lem_10 : dist (auxDef_7108 nd y R s) (auxDef_7108 nd y' R' s) ≤ ∑ v, dist (aux_decl_664 R (y v)) (aux_decl_664 R' (y' v)) :=
  dist_sum_le_lem_20 (aux_sym_10990 nd y R) (aux_sym_10990 nd y' R') rfl (aux_sym_283 s) (aux_ne_zero_lem_515 s)

theorem sum_le_lem_376 (u : aux_sym_6424 M) : ∑ v, aux_sym_6129 (aux_decl_664 R (y v)) u ≤ aux_sym_6129 (auxDef_7108 nd y R s) u := aux_sym_10033.aux_sym_233 (aux_sym_10990 nd y R) (aux_sym_283 s) (aux_ne_zero_lem_515 s) u

theorem sum_eq_lem_110 : (auxDef_7108 nd y R s).aux_sym_181 = ∑ v, (aux_decl_664 R (y v)).aux_sym_181 := (aux_sym_10990 nd y R).sum_eq_lem_765 (aux_ne_zero_lem_515 s)

theorem aux_eq_lem_5141 (s' : OnePoint K) (a : ℝ) : val ((auxDef_7108 nd y R s).step a) = val ((auxDef_7108 nd y R s').step a) := by
  simp only [auxDef_7108, AuxStruct29.aux_eq_lem_9634]
  exact (AuxNs4727.aux_sym_5305 _ (aux_ne_zero_lem_515 s)).trans (AuxNs4727.aux_sym_5305 _ (aux_ne_zero_lem_515 s')).symm

theorem aux_le_lem_4426 (h : ∀ v, y v ≤ y' v) : auxDef_7108 nd y R s ≤ auxDef_7108 nd y' R s := fun a => by
  simp only [auxDef_7108, AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662]
  exact AuxNs4727.aux_le_lem_53 (aux_le_lem_5152 (aux_sym_10990 nd y R) (aux_sym_10990 nd y' R) rfl (fun v => aux_le_lem_7968 R (h v)) a) _

theorem sum_eq_lem_53 (q : Fin k → ℤ) (h : ∀ v, aux_decl_664 R' (y' v) = (aux_decl_664 R (y v)).aux_sym_366 (q v)) :
    auxDef_7108 nd y' R' s = (auxDef_7108 nd y R s).aux_sym_366 (∑ v, q v : ℤ) := by
  simpa [auxDef_7108] using sum_eq_lem_482 (aux_sym_10990 nd y R) (aux_sym_10990 nd y' R') (.refl _) q (fun v => ⟨1, (one_smul K _).symm⟩) h
    (fun w hw => absurd ⟨w, rfl⟩ hw) (aux_sym_283 s) 1 one_ne_zero

theorem aux_eq_lem_12128 {M' : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom M'.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) :
    auxDef_7108 nd (fun v => aux_sym_3844.aux_decl_926 φ hφ (y v)) R s = aux_sym_3844.aux_decl_926 φ hφ (auxDef_7108 nd y R s) :=
  aux_eq_lem_1171 φ hφ (aux_sym_10990 nd y R) (aux_sym_10990 nd (fun v => aux_sym_3844.aux_decl_926 φ hφ (y v)) R) rfl
    (fun v => (aux_eq_lem_7620 φ hφ R (y v)).symm) (aux_sym_283 s)

theorem aux_eq_lem_7169 (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → aux_sym_6424 M) :
    auxDef_7108 nd y R s = aux_decl_664 R (y 0) ⊞₂ aux_decl_664 R (y 1) :=
  aux_eq_lem_5318 (aux_sym_10990 nd y R) (aux_sym_283 s) (aux_ne_zero_lem_515 s)

theorem aux_eq_lem_14503 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → aux_sym_6424 M) : auxDef_7108 nd y R s = aux_decl_664 R (y 0) := aux_eq_lem_13103 (aux_sym_10990 nd y R) (aux_sym_283 s) (aux_ne_zero_lem_515 s)

theorem aux_eq_zero_lem_465 (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → aux_sym_6424 M) : auxDef_7108 nd y R s = 0 := aux_eq_zero_lem_1907 (aux_sym_10990 nd y R) (aux_sym_283 s) (aux_ne_zero_lem_515 s)

omit [Infinite K] in
def move (D : AuxStruct29 M k) (γ : GL (Fin 2) K) : AuxStruct29 M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  aux_sym_6434 v w h e := D.aux_sym_6434 h <| by
    have hd := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hd
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hd)
    linear_combination e
  z := D.z
  R := D.R
  int := D.int

omit [Infinite K] in
private theorem aux_sym_2531 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (aux_sym_283 s).1 + γ 0 1 * (aux_sym_283 s).2,
      γ 1 0 * (aux_sym_283 s).1 + γ 1 1 * (aux_sym_283 s).2) =
      c • aux_sym_283 (γ • s) := by
  have hd := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h₀ => hd (by simp [h₀, h]), by simp [h, aux_sym_283]⟩
    · refine ⟨γ 1 0, h, ?_⟩
      simp [h, aux_sym_283, mul_div_cancel₀]
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h₀ => hd ?_, by simp [h, aux_sym_283]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h₀
    · refine ⟨γ 1 0 * a + γ 1 1, h, ?_⟩
      simp [h, aux_sym_283, mul_div_cancel₀]

theorem aux_eq_lem_4303 [DecidableEq K] (γ : GL (Fin 2) K) {aux_sym_3183 : Fin k ↪ OnePoint K} (h : ∀ v, aux_sym_3183 v = γ • nd v) :
    auxDef_7108 aux_sym_3183 y R (γ • s) = auxDef_7108 nd y R s := by
  have hE : ∀ v, (move (aux_sym_10990 aux_sym_3183 y R) γ).aux_sym_378 v (aux_sym_283 (nd v)) = 0 := by
    intro v
    obtain ⟨c, -, hc⟩ := aux_sym_2531 γ (nd v)
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc
    have aux_sym_6589 := aux_eq_zero_lem_1200 (aux_sym_3183 v)
    simp only [AuxStruct29.aux_sym_378, move, aux_sym_10990, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h v] at aux_sym_6589 ⊢
    linear_combination aux_sym_439 (γ • nd v) 0 0 * hc.1 + aux_sym_439 (γ • nd v) 0 1 * hc.2 + c * aux_sym_6589
  obtain ⟨c, hc₀, hc⟩ := aux_sym_2531 γ s
  have h₁ := eq_of_matrix_det_lem_36 (aux_sym_10990 aux_sym_3183 y R) (move (aux_sym_10990 aux_sym_3183 y R) γ) (↑γ) γ.det_ne_zero (fun _ => rfl) rfl (aux_sym_283 s)
  rw [hc] at h₁
  have h₂ := aux_eq_lem_9663 (aux_sym_10990 aux_sym_3183 y R) (aux_sym_10990 aux_sym_3183 y R) (.refl _) (aux_eq_zero_lem_91 aux_sym_3183 y R)
    (aux_eq_zero_lem_91 aux_sym_3183 y R) (fun _ => rfl) (fun w hw => absurd ⟨w, rfl⟩ hw) (aux_sym_283 (γ • s)) hc₀
  rw [← aux_eq_lem_12281 nd y R s _ hE (fun _ => rfl), h₁, h₂]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem aux_eq_lem_2871 (e : ℕ) (a : K) : (AuxNs1460.aux_decl_111 K p).up e (a : OnePoint K) = (a ^ p ^ e : K) := by
  simp [AuxNs1460.up, AuxNs1460.aux_decl_111, coe_frobeniusEquiv, iterate_frobenius]

omit [Infinite K] in
private theorem aux_eq_lem_15365 (e : ℕ) (s : OnePoint K) :
    ((aux_sym_283 s).1 ^ p ^ e, (aux_sym_283 s).2 ^ p ^ e) = aux_sym_283 ((AuxNs1460.aux_decl_111 K p).up e s) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  cases s with
  | infty => simp [aux_sym_283, AuxNs1460.up, hp]
  | coe a => rw [aux_eq_lem_2871]; simp [aux_sym_283]

omit [Infinite K] in
private theorem aux_eq_lem_7872 (e : ℕ) (s : OnePoint K) (i : Fin 2) :
    aux_sym_439 ((AuxNs1460.aux_decl_111 K p).up e s) 0 i = aux_sym_439 s 0 i ^ p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  cases s with
  | infty => fin_cases i <;> simp [aux_sym_439, AuxNs1460.up, zero_pow hq]
  | coe a =>
    rw [aux_eq_lem_2871]
    fin_cases i
    · simp [aux_sym_439]
    · show -a ^ p ^ e = (-a) ^ p ^ e
      rw [neg_pow, neg_one_pow_char_pow, neg_one_mul]

theorem nnreal_eq_lem_31 (e : ℕ) {aux_sym_3183 : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (AuxNs1460.aux_decl_111 K p).up e (aux_sym_3183 v))
    (hz : ∀ v, aux_decl_664 R' (y' v) = (p : ℝ≥0) ^ e • aux_decl_664 R (y v)) :
    auxDef_7108 aux_sym_3183 y' R' s = (p : ℝ≥0) ^ e • auxDef_7108 nd y R ((AuxNs1460.aux_decl_111 K p).up e s) := by
  unfold auxDef_7108
  rw [← aux_eq_lem_15365]
  exact aux_sym_10033.aux_decl_111 p e (aux_sym_10990 nd y R) (aux_sym_10990 aux_sym_3183 y' R') (aux_sym_283 s) (aux_ne_zero_lem_515 s)
    (fun v i => (congrArg (fun t => aux_sym_439 t 0 i) (h v)).trans (aux_eq_lem_7872 p e (aux_sym_3183 v) i)) hz

end aux_sym_4249.aux_sym_1256.AuxNs1811
