module
public import Proofs.Measure.MeasureZmodPrime34
import Proofs.Measure.MeasureZmodPrime45

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs4085
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n j j' : ℕ}

inductive AuxStruct27 (D : AuxNs413 W) (E : aux_sym_1797 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | aux_sym_3864 {η l : ℝ} (h : aux_sym_1256.aux_sym_5591 p η l) (hI : aux_sym_3054 η l ⊆ aux_decl_165 p) (L : AuxNs896 D η l) {j : ℕ} (hj : j ≤ n) :
      AuxStruct27 D E ((L.G j).up n E) (low D n (aux_sym_6937 η l) j E)
  | top : AuxStruct27 D E (aux_sym_9505 W E) (aux_sym_9505 W E)

structure AuxStruct302 (D : AuxNs413 W) (γ : ℝ → ℝ≥0) (X : ∀ j, aux_sym_6687 W j) : Prop where
  aux_sym_8338 : aux_sym_5666 p γ
  span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : aux_sym_1797 → ZMod (p ^ n)⦄, AuxNs2909 E → Span (AuxStruct27 D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, AuxNs2909 E → X j (fun ω => β * E ω) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i →
    AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)

variable {D : AuxNs413 W} [W.IsDense] {E : aux_sym_1797 → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0} {X X' : ∀ j, aux_sym_6687 W j}

omit [W.IsDense] in
theorem aux_eq_lem_15313 (x : aux_sym_6687 W j) : x.up j = x := funext fun _ => congrArg x (funext fun _ => eq_of_zmod_lem_193 _)

theorem aux_eq_lem_12615 (hp : 7 ≤ p) (hE : AuxNs2909 E) (h : aux_sym_5666 p γ) (hj : j ≤ n) :
    aux_sym_6129 (aux_sym_9505 W E) (low D n γ j E) = j * integralPrimeNnrealDef_3 p γ := by
  have one : aux_sym_9505 W E = low D n 1 n E := by
    rw [← aux_sym_10185 (D := D) hE]
    exact AuxNs4970.aux_eq_lem_1282 (fun i hi => by simp [aux_sym_853, hi]) E
  rw [one, aux_lem_11699 hp hE AuxNs4970.aux_lem_24873 h le_rfl, min_eq_right hj]
  simp [integralPrimeNnrealDef, integralPrimeNnrealDef_3]

variable (D) in
theorem aux_lem_5915 (hp : 7 ≤ p) (hE : AuxNs2909 E) : ∃ h_step_14826, AuxNs6542 (aux_sym_6141 W n E) h_step_14826 (AuxNs4970.zmodDef_190 D E) (AuxStruct27 D E) := by
  obtain ⟨h_step_14826, aux_sym_2786, aux_sym_10934⟩ := aux_lem_18324 D hE
  have mass : ∀ {η l : ℝ} (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l) {j : ℕ} (hj : j ≤ n),
      aux_sym_6129 (aux_sym_9505 W E) (low D n (aux_sym_6937 η l) j E) = aux_sym_6129 (aux_sym_9505 W E) ((L.G j).up n E) := fun h L j hj => by
    rw [aux_eq_lem_12615 hp hE (aux_sym_9561 _ _) hj, ((L.good j).zmod_lt_lem_8 h hj).2.2.2.2.1 E hE, integralPrimeNnrealDef_3, h.integral_eq_lem_21.1]
  refine ⟨h_step_14826, aux_sym_2786, AuxNs4970.aux_lem_26008 hE, aux_sym_10934, fun x y hx => ?_, fun x y hx => ?_, fun x y x' y' hx hx' => ?_⟩
  · cases hx with
    | aux_sym_3864 h hI L hj => exact aux_mem_lem_1745 (aux_sym_9561 _ _) _
    | top => exact ⟨_, fun _ => AuxNs4970.aux_lem_24873, (aux_sym_10185 hE).symm⟩
  · cases hx with
    | aux_sym_3864 h hI L hj => exact aux_lem_20519 h L hj hE
    | top => exact aux_sym_7087.aux_sym_169 _ _
  · cases hx with
    | aux_sym_3864 h hI L hj =>
      cases hx' with
      | aux_sym_3864 h' hI' L' hj' =>
        rw [aux_eq_lem_14130 h h' hI hI' L L' hj hj' hE, aux_lem_11699 hp hE (aux_sym_9561 _ _) (aux_sym_9561 _ _) hj]
      | top => rw [aux_sym_876, mass h L hj, aux_sym_876]
    | top =>
      cases hx' with
      | aux_sym_3864 h' hI' L' hj' => exact (mass h' L' hj').le
      | top => exact le_rfl

namespace AuxStruct302
variable (hp : 7 ≤ p) (F : AuxStruct302 D γ X)
include hp F
theorem aux_sym_3679 (hj : j ≤ n) (hE : AuxNs2909 E) : aux_sym_7087 (aux_sym_6141 W n E) ((X j).up n E) (low D n γ j E) :=
  let ⟨_, G⟩ := aux_lem_5915 D hp hE
  G.aux_lem_29589 (F.span hj hE)
theorem aux_sym_4277 (F' : AuxStruct302 D γ' X') (hj : j ≤ n) (hj' : j' ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 ((X j).up n E) ((X' j').up n E) = aux_sym_6129 (low D n γ j E) (low D n γ' j' E) :=
  let ⟨_, G⟩ := aux_lem_5915 D hp hE
  G.aux_eq_lem_5742 (F.span hj hE) (F'.span hj' hE)
theorem aux_sym_127 (hj : j ≤ n) (hE : AuxNs2909 E) : aux_sym_6129 (aux_sym_9505 W E) ((X j).up n E) = aux_sym_6129 (aux_sym_9505 W E) (low D n γ j E) :=
  let ⟨_, G⟩ := aux_lem_5915 D hp hE
  G.aux_eq_lem_5742 (.gen .top) (F.span hj hE)
theorem aux_lem_575 (F' : AuxStruct302 D γ' X') (hj : j ≤ n) (hE : AuxNs2909 E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_lem, dist_lem, ← aux_sym_2604, ← aux_sym_2604, ← aux_sym_2604, ← aux_sym_2604,
    F.aux_sym_4277 hp F hj hj hE, F'.aux_sym_4277 hp F' hj hj hE, F.aux_sym_4277 hp F' hj hj hE]
end AuxStruct302

theorem of_nnreal_lem_274 (hp : 7 ≤ p) (hE : AuxNs2909 E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, aux_sym_5666 p (δ i)) {x : W.M.F}
    (h : aux_sym_7087 (aux_sym_6141 W n E) x (nnreal_aux_3 D n δ E)) : AuxNs3846 x := by
  simpa using (aux_sym_7087.aux_sym_1611 hE (by omega) hδ h).1 0

theorem AuxStruct302.aux_sym_2841 (hp : 7 ≤ p) (F : AuxStruct302 D γ X) (hj : j ≤ n) : AuxStruct273 ((X j).up n) :=
  ⟨(F.eqv j).comp (zmod_lem_146 hj), fun _ hE => of_nnreal_lem_274 hp hE (of_nnreal_lem_108 F.aux_sym_8338 j) (F.aux_sym_3679 hp hj hE)⟩

theorem aux_lem_15766 {η l : ℝ} (h : aux_sym_1256.aux_sym_5591 p η l) (hI : aux_sym_3054 η l ⊆ aux_decl_165 p) (L : AuxNs896 D η l) : AuxStruct302 D (aux_sym_6937 η l) L.G where
  aux_sym_8338 := aux_sym_9561 η l
  span _ _ hj _ _ := .gen (.aux_sym_3864 h hI L hj)
  eqv j := (L.good j).aux_sym_2841.eqv
  unit j := (L.good j).unit
  sh _ _ _ i := zmod_lem_108 h L i

theorem aux_lem_33198 : AuxStruct302 D 0 fun _ _ => 0 where
  aux_sym_8338 := AuxNs4970.aux_lem_25878
  span n j _ E hE := by
    have : low D n 0 j E = 0 := by
      rw [← AuxNs4970.aux_eq_zero_lem_521 (D := D) hE]
      exact AuxNs4970.aux_eq_lem_1282 (fun i _ => by simp [aux_sym_853]) E
    rw [this]
    exact .zero
  eqv _ g _ _ := aux_sym_9332 g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl

theorem AuxStruct302.smul (F : AuxStruct302 D γ X) (c : ℝ≥0) : AuxStruct302 D (c • γ) fun j E => c • X j E where
  aux_sym_8338 := F.aux_sym_8338.smul c
  span n j hj E hE := by
    have : low D n (c • γ) j E = c • low D n γ j E := by
      rw [low, low, ← AuxNs4970.eq_of_nnreal_lem_90 hE (of_nnreal_lem_108 F.aux_sym_8338 j)]
      exact AuxNs4970.aux_eq_lem_1282 (fun i _ => by simp [aux_sym_853]) E
    exact this ▸ (F.span hj hE).smul c
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by rw [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c

theorem aux_lem_2157 {κ : ZMod (p ^ n)} {x x' y y' : aux_sym_6687 W n} (hx : AuxStruct273 x) (hx' : AuxStruct273 x')
    (hxx : ∀ E, AuxNs2909 E → AuxNs3846 (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y') (s : AuxNs4970.AuxStruct242 κ x y) (s' : AuxNs4970.AuxStruct242 κ x' y') :
    AuxNs4970.AuxStruct242 κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := fun E E' hE => by
  have aux_sym_2044 : ∀ {L}, AuxNs2909 (aux_sym_352 L E') →
      (x L ⊞₂ x' L) ⊞₂ (y E' ⊞₂ y' E') = (x L ⊞₂ y E') ⊞₂ (x' L ⊞₂ y' E') := fun hL => by
    obtain ⟨h₁, h₂, ind⟩ := aux_sym_3104.1 hL
    exact (dist_eq_lem_155 ind (hx.aux_sym_3123 _ h₁) (hx'.aux_sym_3123 _ h₁) (hxx _ h₁) (hx.eqv.aux_sym_35 h₁) (hx'.eqv.aux_sym_35 h₁) (hy.aux_sym_35 h₂)
      (hy'.aux_sym_35 h₂)).2.2.symm
  beta_reduce
  rw [aux_sym_2044 hE, aux_sym_2044 (AuxNs4970.of_zmod_lem_22 hE κ), s E E' hE, s' E E' hE]

theorem AuxStruct302.box (hp : 7 ≤ p) (F : AuxStruct302 D γ X) (F' : AuxStruct302 D γ' X') : AuxStruct302 D (γ + γ') fun j E => X j E ⊞₂ X' j E := by
  have span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : aux_sym_1797 → ZMod (p ^ n)⦄, AuxNs2909 E →
      Span (AuxStruct27 D E) ((X j).up n E ⊞₂ (X' j).up n E) (low D n (γ + γ') j E) := fun n j hj E hE => by
    have : low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
      rw [low, low, low, ← (integral_finset_eq_of_zmod_lem (of_nnreal_lem_108 F.aux_sym_8338 j) (of_nnreal_lem_108 F'.aux_sym_8338 j) 1 hE).1]
      exact AuxNs4970.aux_eq_lem_1282 (fun i _ => by by_cases hi : i < j <;> simp [aux_sym_853, hi]) E
    exact this ▸ (F.span hj hE).box (F'.span hj hE)
  exact {
    aux_sym_8338 := F.aux_sym_8338.add F'.aux_sym_8338
    span := span
    eqv j g E hE := by rw [aux_sym_5795, F.eqv j g E hE, F'.eqv j g E hE]
    unit j β E hE := by rw [F.unit j β E hE, F'.unit j β E hE]
    sh n j j' i hj hj' hi := aux_lem_2157 (F.aux_sym_2841 hp hj) (F'.aux_sym_2841 hp hj)
      (fun E hE =>
        let ⟨_, G⟩ := aux_lem_5915 D hp hE
        of_nnreal_lem_274 hp hE (of_nnreal_lem_108 (F.aux_sym_8338.add F'.aux_sym_8338) j) (G.aux_lem_29589 (span hj hE)))
      (F.aux_sym_2841 hp hj').eqv (F'.aux_sym_2841 hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi) }

variable (D) in
theorem aux_lt_lem_405 (hp : 7 ≤ p) (h : aux_sym_8188 p γ) {ε : ℝ} (hε : 0 < ε) : ∃ γ' X, AuxStruct302 D γ' X ∧ aux_decl_804 p γ γ' < ε := by
  obtain ⟨k, η, l, c, par, lt⟩ := nnreal_sum_lt_lem hp h hε
  obtain ⟨X, F⟩ : ∃ X, AuxStruct302 D (∑ i, c i • aux_sym_6937 (η i) (l i)) X := by
    refine Finset.sum_induction _ (fun γ => ∃ X, AuxStruct302 D γ X) (fun _ _ ⟨_, F⟩ ⟨_, F'⟩ => ⟨_, F.box hp F'⟩)
      ⟨_, aux_lem_33198⟩ fun i _ => ?_
    obtain ⟨L⟩ := aux_lem_16527 (D := D) (par i).1
    exact ⟨_, (aux_lem_15766 (par i).1 (par i).2 L).smul (c i)⟩
  exact ⟨_, X, F, lt⟩

end aux_sym_4249.AuxNs4096.AuxNs4085
