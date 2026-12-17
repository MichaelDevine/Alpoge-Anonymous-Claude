import Proofs.General.AuxLemmas1399

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388.WittMatrixNs
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.E.AuxStruct286 (AuxNs163)

section Cone
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem dist_le_of_nnreal_lem_25 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (h_step_46627 : (c + 2) * aux_sym_2804 z ^ 2 - κ ≤ aux_sym_6129 h z) (h_step_12512 : dist h V ≤ c * aux_sym_2804 z)
    (hzV : aux_sym_6129 z V = 2 * aux_sym_2804 z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := aux_lem_27896 h (c • z) V
  rw [eq_of_nnreal_lem_359] at hy
  have hn := aux_eq_lem_15214 (c • z) V
  rw [aux_eq_lem_14871, aux_sym_1725] at hn
  have hsq : dist h V ^ 2 ≤ (c * aux_sym_2804 z) ^ 2 := pow_le_pow_left₀ dist_nonneg h_step_12512 2
  rw [dist_lem] at hsq
  have hd := dist_lem h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_nnreal_eq_lem_6 {z V : X} {κ : ℝ}
    (h_step_29830 : aux_sym_6129 V V + 4 * aux_sym_2804 z ^ 2 - 4 * aux_sym_6129 z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_lem V ((2 : ℝ≥0) • z)
  rw [aux_eq_lem_14871, eq_of_nnreal_lem_359, ← aux_sym_2604, aux_sym_876 V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← h_step_29830]
  ring_nf

theorem dist_nnreal_le_lem (z V : X) (c : ℝ≥0) :
    dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← aux_sym_2792 c 2 z]
  simpa using dist_lem_19 (c • z) V (c • z) ((2 : ℝ≥0) • z)

theorem dist_le_of_nnreal_lem_18 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (h_step_46627 : (c + 2) * aux_sym_2804 z ^ 2 - κ ≤ aux_sym_6129 h z) (h_step_12512 : dist h V ≤ c * aux_sym_2804 z)
    (hzV : aux_sym_6129 z V = 2 * aux_sym_2804 z ^ 2 - κ) (h_step_29830 : aux_sym_6129 V V + 4 * aux_sym_2804 z ^ 2 - 4 * aux_sym_6129 z V = 2 * κ) :
    dist h ((c + 2) • z) ≤ √(2 * κ) :=
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (dist_le_of_nnreal_lem_25 h_step_46627 h_step_12512 hzV) (dist_nnreal_le_lem z V c)
    _ = √(2 * κ) := by rw [zero_add, dist_nnreal_eq_lem_6 h_step_29830]

omit [AuxNs355 X] in
theorem dist_eq_of_nnreal_lem_10 {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * aux_sym_2804 x := by
  have h := aux_sym_10020.dist_nnreal_fld c 1 x
  rw [one_smul] at h
  rw [h, aux_sym_10020.aux_sym_2804, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end Cone

section Strong
variable {p : ℕ} [Fact p.Prime] (W : aux_sym_1256.zmodPrimeDef_17 p)

theorem eq_of_zmod_lem_368 {k : ℕ} {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (a b : W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    aux_decl_254 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have aux_sym_3145 : N 0 ≠ N 1 := hN.ne (by simp)
  unfold aux_decl_254
  refine (aux_sym_1256.eq_of_finset_lem_73 p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro v aux_sym_6589
    simp only [Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
    rcases aux_sym_6589 with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro v aux_sym_6589 hv'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 aux_sym_6589
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hv'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (aux_sym_1256.aux_eq_lem_6162 p _ s aux_sym_3145).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

theorem dist_sum_le_of_zmod_lem {k : ℕ} {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (z z' : Fin k → W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (aux_decl_254 p N z s) (aux_decl_254 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold aux_decl_254
  refine (aux_sym_1256.dist_sum_le_lem_6 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem zmod_dist_le_lem_20 (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F) (s : AuxNs265 p)
    (hN : Function.Injective (fun v => (N v : ZMod p))) :
    dist (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u (auxDef_5373 s)) (u 0 ⊞₂ u 1) ≤
      ∑ v : Fin k, aux_sym_2804 (u v.succ.succ) := by
  have hK : Function.Injective (fun v => algHomZmodDef_7 (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have h_step_16059 := eq_of_zmod_lem_368 W hK (u 0) (u 1) (auxDef_5373 s)
  calc dist (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u (auxDef_5373 s)) (u 0 ⊞₂ u 1)
      = dist (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u (auxDef_5373 s))
          (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u' (auxDef_5373 s)) := by rw [h_step_16059]
    _ ≤ ∑ v, dist (u v) (u' v) := dist_sum_le_of_zmod_lem W hK u u' _
    _ = ∑ v : Fin k, aux_sym_10020.aux_sym_2804 (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', aux_sym_10020.aux_sym_2804]

end Strong

section AuxNs5479
variable {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ]

theorem aux_eq_lem_9453 {top : B → σ} (ht : Function.Injective top) (bot : B → σ)
    (c : B → R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    auxDef_653 top bot c w (top β) l = w (top β) l + c β * w (bot β) l := by
  simp only [auxDef_653]
  rw [Finset.sum_eq_single β (fun β' _ h => by simp [ht.ne h]) (by simp)]
  simp

theorem aux_eq_lem_2322 {top : B → σ} (bot : B → σ) (c : B → R) (w : σ → 𝒜 → R)
    {α : σ} (h : ∀ β, top β ≠ α) (l : 𝒜) : auxDef_653 top bot c w α l = w α l := by
  simp [auxDef_653, h]

omit [CommRing R] [Fintype B] [DecidableEq σ] in
theorem aux_eq_lem_11259 {top bot : B → σ} {f g : σ → 𝒜 → R} (htop : ∀ β, f (top β) = g (top β))
    (hbot : ∀ β, f (bot β) = g (bot β))
    (h_step_4318 : ∀ α, (∀ β, top β ≠ α) → (∀ β, bot β ≠ α) → f α = g α) : f = g := by
  funext α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    exact htop β
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    exact hbot β
  simp only [not_exists] at h h'
  exact h_step_4318 α h h'

omit [Fintype B] [DecidableEq σ] in
def auxDef_9110 (bot : B → σ) (d : R) : σ → R := Function.extend bot (fun _ => d) 1

omit [Fintype B] [DecidableEq σ] in
theorem aux_eq_lem_2057 {bot : B → σ} (hb : Function.Injective bot) (d : R) (β : B) :
    auxDef_9110 bot d (bot β) = d :=
  hb.extend_apply _ _ β

omit [Fintype B] [DecidableEq σ] in
theorem aux_eq_lem_4018 {bot : B → σ} (d : R) {α : σ} (h : ∀ β, bot β ≠ α) :
    auxDef_9110 bot d α = 1 :=
  Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e

def auxDef_6562 (top bot : B → σ) (x y : R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  auxDef_653 bot top (fun _ => 1) (auxDef_2502 (auxDef_9110 bot (y - x)) (auxDef_653 top bot (fun _ => x) w))

theorem aux_eq_lem_2171 {top bot : B → σ} (x y : R) (w : σ → 𝒜 → R) {α : σ}
    (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) (l : 𝒜) : auxDef_6562 top bot x y w α l = w α l := by
  rw [auxDef_6562, aux_eq_lem_2322 _ _ _ h', auxDef_2502, aux_eq_lem_4018 _ h',
    one_mul, aux_eq_lem_2322 _ _ _ h]

variable {top bot : B → σ} (ht : Function.Injective top) (hb : Function.Injective bot)
  (aux_sym_9193 : ∀ β β', top β ≠ bot β')
include ht aux_sym_9193

theorem aux_eq_lem_7157 (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    auxDef_6562 top bot x y w (top β) l = w (top β) l + x * w (bot β) l := by
  rw [auxDef_6562, aux_eq_lem_2322 _ _ _ (fun β' => (aux_sym_9193 β β').symm), auxDef_2502,
    aux_eq_lem_4018 _ (fun β' => (aux_sym_9193 β β').symm), one_mul, aux_eq_lem_9453 ht]

include hb in
theorem aux_eq_lem_8794 (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    auxDef_6562 top bot x y w (bot β) l = w (top β) l + y * w (bot β) l := by
  rw [auxDef_6562, aux_eq_lem_9453 hb, auxDef_2502, auxDef_2502, aux_eq_lem_2057 hb,
    aux_eq_lem_4018 _ (fun β' => (aux_sym_9193 β β').symm), aux_eq_lem_9453 ht,
    aux_eq_lem_2322 _ _ _ (fun β' => aux_sym_9193 β' β)]
  ring

end AuxNs5479

section Swap
variable {σ B : Type} {top bot : B → σ}

def auxDef_9517 (top bot : B → σ) : σ → σ := Function.extend top bot (Function.extend bot top id)

theorem aux_eq_lem_796 (ht : Function.Injective top) (β : B) :
    auxDef_9517 top bot (top β) = bot β :=
  ht.extend_apply _ _ β

theorem aux_eq_lem_13073 (hb : Function.Injective bot) (aux_sym_9193 : ∀ β β', top β ≠ bot β')
    (β : B) : auxDef_9517 top bot (bot β) = top β := by
  rw [auxDef_9517, Function.extend_apply' _ _ _ fun ⟨β', e⟩ => aux_sym_9193 β' β e, hb.extend_apply]

theorem aux_eq_lem_15042 {α : σ} (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) :
    auxDef_9517 top bot α = α := by
  rw [auxDef_9517, Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e,
    Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h' β e, id]

theorem aux_lem_16394 (ht : Function.Injective top) (hb : Function.Injective bot)
    (aux_sym_9193 : ∀ β β', top β ≠ bot β') : Function.Involutive (auxDef_9517 top bot) := by
  intro α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    rw [aux_eq_lem_796 ht, aux_eq_lem_13073 hb aux_sym_9193]
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    rw [aux_eq_lem_13073 hb aux_sym_9193, aux_eq_lem_796 ht]
  simp only [not_exists] at h h'
  rw [aux_eq_lem_15042 h h', aux_eq_lem_15042 h h']

theorem aux_eq_lem_6108 {R 𝒜 : Type} [CommRing R] [Fintype B] [DecidableEq σ]
    (ht : Function.Injective top) (hb : Function.Injective bot) (aux_sym_9193 : ∀ β β', top β ≠ bot β')
    (x y : R) (w : σ → 𝒜 → R) :
    auxDef_6562 top bot x y w ∘ auxDef_9517 top bot = auxDef_6562 top bot y x w := by
  refine aux_eq_lem_11259 (top := top) (bot := bot) (fun β => ?_) (fun β => ?_) (fun α h h' => ?_)
  · funext l
    simp only [Function.comp_apply, aux_eq_lem_796 ht, aux_eq_lem_8794 ht hb aux_sym_9193,
      aux_eq_lem_7157 ht aux_sym_9193]
  · funext l
    simp only [Function.comp_apply, aux_eq_lem_13073 hb aux_sym_9193, aux_eq_lem_8794 ht hb aux_sym_9193,
      aux_eq_lem_7157 ht aux_sym_9193]
  · funext l
    simp only [Function.comp_apply, aux_eq_lem_15042 h h', aux_eq_lem_2171 _ _ _ h h']

end Swap

section Frames
variable {A : AuxStruct6} {𝒜 σ : Type} (P : A.aux_sym_7730)

theorem aux_lem_31558 {w : σ → 𝒜 → A.AuxStruct4} {u : σ → A.AuxStruct4} (hw : AuxNs6901 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) : AuxNs6901 P (auxDef_2502 u w) := by
  have hu0 : ∀ α, IsUnit ((P.2 (u α)).coeff 0) := fun α => by
    simpa using (hu α).map (WittVector.constantCoeff (p := P.1) (R := aux_sym_1256.aux_sym_7932 P.1))
  unfold AuxNs6901 AuxNs564 at hw ⊢
  convert hw.units_smul (fun α => (hu0 α).unit) using 1
  funext α l
  simp [auxDef_2502, WittVector.mul_coeff_zero, Units.smul_def]

theorem aux_lem_10801 {B : Type} {bot : B → σ} (hb : Function.Injective bot) {d : A.AuxStruct4}
    (hd : IsUnit (P.2 d)) (α : σ) : IsUnit (P.2 (auxDef_9110 bot d α)) := by
  by_cases h : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h
    rwa [aux_eq_lem_2057 hb]
  · rw [aux_eq_lem_4018 _ (fun β e => h ⟨β, e⟩), map_one]
    exact isUnit_one

theorem matrix_lem_129 {B : Type} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hb : Function.Injective bot) (aux_sym_9193 : ∀ β β', top β ≠ bot β') (w : σ → 𝒜 → A.AuxStruct4) (Q c : A.AuxStruct4)
    (t : AuxNs265 P.1) (h : P.2 Q * t = P.2 c) :
    matrixDef_287 top bot t (Matrix.of fun α l => P.2 (auxDef_2502 (auxDef_9110 bot Q) w α l)) =
      Matrix.of fun α l =>
        P.2 (auxDef_2502 (auxDef_9110 bot Q) (auxDef_653 top bot (fun _ => c) w) α l) := by
  funext α l
  simp only [matrixDef_287, auxDef_653, auxDef_2502, Matrix.of_apply, map_mul, map_add, map_sum, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : top β = α
  · subst e
    simp only [↓reduceIte, aux_eq_lem_2057 hb, aux_eq_lem_4018 _ (fun β' => (aux_sym_9193 β β').symm),
      map_one, one_mul, map_mul, ← h]
    ring
  · simp [e]

variable {n : ℕ} (S : AuxNs218 A n) [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]

theorem eq_of_nnreal_lem_129 {P : A.aux_sym_7730} (hP : P ∈ S.W) {E : aux_sym_7357 A n P 𝒜}
    (aux_sym_4795 : AuxNs2909 fun ω α => E α ω) {w : σ → 𝒜 → A.AuxStruct4} {u : σ → A.AuxStruct4} (hw : AuxNs6901 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) (a : σ × Fin n → ℝ≥0) :
    S.aux_sym_283 (auxDef_2502 u w) a P E = S.aux_sym_283 w a P E := by
  have e := (S.cont P hP).aux_sym_5969.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α)) aux_sym_4795
    hw hu
  simp only [AuxNs218.aux_sym_283, auxDef_2502, map_mul]
  exact e

end Frames
theorem of_zmod_lem_262 {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : AuxNs265 p) - (b : AuxNs265 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p) (a : ZMod p) =
      algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective e'

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388.WittMatrixNs
