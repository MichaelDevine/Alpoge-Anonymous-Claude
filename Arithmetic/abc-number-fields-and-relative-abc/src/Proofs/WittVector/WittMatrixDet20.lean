import Proofs.WittVector.WittMatrixDet19

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs3135

variable {p : ℕ} [Fact p.Prime]

theorem matrix_lem_148 (σ : Type) [Fintype σ] [DecidableEq σ] : AuxNs564 (1 : Matrix σ σ (AuxNs265 p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (AuxNs265 p)) α l).coeff 0) = fun α =>
      Pi.single α (1 : aux_sym_1256.aux_sym_7932 p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold AuxNs564
  rw [key]
  convert (Pi.basisFun (aux_sym_1256.aux_sym_7932 p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem aux_le_lem_6153 {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem le_of_dist_lem_12 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y x' y' : X)
    {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |aux_sym_6129 x y - aux_sym_6129 x' y'| ≤ aux_sym_2804 x * ε + (aux_sym_2804 y + ε) * ε := by
  have first : |aux_sym_6129 x y - aux_sym_6129 x y'| ≤ aux_sym_2804 x * ε :=
    (aux_le_lem_3977 x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (aux_sym_6881 x))
  have hny : aux_sym_2804 y' ≤ aux_sym_2804 y + ε := by
    have := dist_triangle y' y 0
    simp only [aux_sym_10020.aux_sym_2804] at *
    linarith
  have second : |aux_sym_6129 x y' - aux_sym_6129 x' y'| ≤ (aux_sym_2804 y + ε) * ε := by
    rw [aux_sym_876 x y', aux_sym_876 x' y']
    exact (aux_le_lem_3977 y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((aux_sym_6881 y').trans hny))
  calc |aux_sym_6129 x y - aux_sym_6129 x' y'| = |(aux_sym_6129 x y - aux_sym_6129 x y') + (aux_sym_6129 x y' - aux_sym_6129 x' y')| := by ring_nf
    _ ≤ |aux_sym_6129 x y - aux_sym_6129 x y'| + |aux_sym_6129 x y' - aux_sym_6129 x' y'| := abs_add_le _ _
    _ ≤ aux_sym_2804 x * ε + (aux_sym_2804 y + ε) * ε := add_le_add first second

end AuxNs3135

open AuxNs3135 in
theorem aux_lem_5533 : AuxNs3135 := by
  intro h_step_10567 p _ _ W n ζ ξ κ _ _ hex h_step_39066 aux_sym_6778 A σ _ _ _ _ Z w a b aux_sym_5944 hw
  obtain ⟨κ₁, l, h_step_1297⟩ := hex.zeta
  obtain ⟨E, hE, h_step_42453⟩ := aux_sym_6778 (I := Bool) (τ := fun _ => σ) Z w
      (fun _ => (1 : Matrix σ σ (AuxNs265 p)))
    (fun i => if i then a else b) aux_sym_5944 hw fun _ => matrix_lem_148 σ
  have hG := h_step_1297.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * AuxNs1028.aux_decl_156 σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |aux_sym_6129 (ξ Z w a) (ξ Z w b) - G| ≤
      (aux_sym_2804 (ξ Z w a) + aux_sym_2804 (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := h_step_42453 ε hε
    have h_step_30885 : ∀ c : σ × Fin n → ℝ≥0, aux_sym_7087 (aux_sym_2222 hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (aux_sym_2222 hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [h_step_39066.base E c hE] at h
      exact (h_step_10567 p W.M fun _ => aux_sym_2222 hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have aux_sym_572 := h_step_30885 a (by simpa using hN true)
    have aux_sym_3338 := h_step_30885 b (by simpa using hN false)
    have hip : aux_sym_6129 (aux_sym_2222 hΦ (ζ E a)) (aux_sym_2222 hΦ (ζ E b)) = G := by
      rw [aux_sym_3844.aux_eq_lem_15852]; exact hG
    have := le_of_dist_lem_12 (ξ Z w a) (ξ Z w b) _ _ aux_sym_572 aux_sym_3338
    rw [hip] at this
    nlinarith
  have h0 := aux_le_lem_6153 (add_nonneg (aux_sym_6881 _) (aux_sym_6881 _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs6850

variable {p : ℕ} [Fact p.Prime]

theorem aux_eq_lem_8815 {L : Type*} [aux_sym_7861 L] {x y : aux_sym_6440 L} (h : ∀ ε > 0, aux_sym_7087 x y ε) : x = y := by
  have le : ∀ {x y : aux_sym_6440 L}, (∀ ε > 0, aux_sym_7087 x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact aux_sym_6440.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem of_zmod_lem_46 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {q : ℕ} [NeZero q] {E : σ → aux_sym_1797 → ZMod q}
    (hE : AuxNs2909 fun ω α => E α ω) (i : τ ↪ σ) : AuxNs2909 fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (aux_sym_1256.aux_lem_30302 f hf)

theorem of_matrix_coeff_lem {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ)
    (M : Matrix τ σ (AuxNs265 p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : AuxNs564 M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (aux_sym_1256.aux_sym_7932 p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold AuxNs564
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end AuxNs6850

open AuxNs6850 in
theorem AuxNs2251 : AuxNs6850 := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a aux_sym_5944 hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let aux_sym_3610 : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (AuxNs265 p) := fun b => match b with
    | false => (1 : Matrix σ σ (AuxNs265 p))
    | true => S.map (Int.cast : ℤ → AuxNs265 p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have aux_sym_4856 : AuxNs564 (S.map (Int.cast : ℤ → AuxNs265 p)) := of_matrix_coeff_lem i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have aux_sym_9669 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], AuxNs564 (1 : Matrix ρ ρ (AuxNs265 p)) :=
      fun {ρ} _ _ =>
    of_matrix_coeff_lem (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, aux_sym_3679⟩ := tr Z w L b aux_sym_5944 hw fun b => by cases b; exacts [aux_sym_9669, aux_sym_4856]
  have h_step_53596 : AuxNs2909 fun ω k => E (i k) ω := of_zmod_lem_46 hE i
  have aux_sym_425 : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : AuxNs2909 fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert h_step_53596 using 3 with ω k
    exact congrFun (congrFun aux_sym_425 k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (AuxNs265 p)) a' hE hU aux_sym_9669
  rw [aux_sym_425, rule.base _ a' h_step_53596, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have h_step_29763 : S.map (Int.cast : ℤ → AuxNs265 p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine aux_eq_lem_8815 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := aux_sym_3679 (ε / 2) (half_pos hε)
  have h0 : aux_sym_7087 (aux_sym_2222 hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : aux_sym_7087 (aux_sym_2222 hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → AuxNs265 p)) a' := sub.trans pulled
    rw [e, ← h_step_29763]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs5594

variable {p : ℕ} [Fact p.Prime]

theorem of_matrix_det_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (AuxNs265 p))
    (hM : IsUnit M.det) : AuxNs564 M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem aux_eq_lem_8815 (h_step_10567 : AuxNs3848) {M : aux_sym_3844.{0} (aux_sym_1256.aux_sym_7932 p)} {x y : M.F}
    (h : ∀ ε > 0, aux_sym_7087 x y ε) : x = y := by
  have hx : eventuallyFilterDef_6 p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using AuxNs4096.aux_sym_7087.aux_sym_169 x le_rfl⟩
  have hy : eventuallyFilterDef_6 p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D :=
              pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (h_step_10567 p M (fun _ => x)).2.1 x y hx hy

end AuxNs5594

open AuxNs5594 in
theorem aux_lem_15183 : AuxNs5594 := by
  intro h_step_10567 p _ _ W n ζ ξ κ _ _ _ h_step_39066 hT σ _ _ M a hM hbase A _ _ Z w aux_sym_5944 hw
  obtain ⟨E, hE, h_step_42453⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1)
      (fun _ => a) aux_sym_5944 hw
    (fun b => by cases b
                 · exact of_matrix_det_lem_2 1 (by simp)
                 · exact of_matrix_det_lem_2 M hM)
  have aux_sym_1626 : ξ E M a = ξ E 1 a := (hbase E hE).trans (h_step_39066.base E a hE).symm
  refine aux_eq_lem_8815 h_step_10567 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := h_step_42453 (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [aux_sym_1626] at top
  simpa using (top.symm.trans bot)

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (aux_sym_7087 auxDef_4375 AuxNs5727)

namespace AuxNs5140

variable {p : ℕ} [Fact p.Prime]

def wittMatrixFinsetDef {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (aux_sym_1256.aux_sym_7932 p)ˣ) :
    Matrix σ σ (AuxNs265 p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : aux_sym_1256.aux_sym_7932 p) else 1

theorem aux_eq_lem_474 {σ : Type} [DecidableEq σ] (t : σ → (aux_sym_1256.aux_sym_7932 p)ˣ) :
    wittMatrixFinsetDef ∅ t = 1 := by
  simp [wittMatrixFinsetDef]

theorem witt_matrix_eq_lem {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (aux_sym_1256.aux_sym_7932 p)ˣ) :
    wittMatrixFinsetDef Finset.univ t = Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : aux_sym_1256.aux_sym_7932 p) := by
  simp [wittMatrixFinsetDef]

theorem of_finset_lem_150 [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ}
    (hβ : β ∉ s)
    (t : σ → (aux_sym_1256.aux_sym_7932 p)ˣ) : wittMatrixFinsetDef (insert β s) t =
        aux_sym_4969 β (t β) (wittMatrixFinsetDef s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [wittMatrixFinsetDef, aux_sym_4969, hβ]
    · simp [wittMatrixFinsetDef, aux_sym_4969, Matrix.diagonal_apply_ne _ hα]
  · simp [wittMatrixFinsetDef, aux_sym_4969, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem of_finset_lem_37 [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (t : σ → (aux_sym_1256.aux_sym_7932 p)ˣ) :
    AuxNs564 (wittMatrixFinsetDef s t) := by
  let u : σ → (aux_sym_1256.aux_sym_7932 p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (wittMatrixFinsetDef s t α l).coeff 0) = u • fun α =>
      Pi.basisFun (aux_sym_1256.aux_sym_7932 p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [wittMatrixFinsetDef, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [wittMatrixFinsetDef, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold AuxNs564
  rw [e]
  exact (Pi.basisFun (aux_sym_1256.aux_sym_7932 p) σ).linearIndependent.units_smul u

theorem aux_eq_lem_11285 (lim : AuxNs3848) {M : aux_sym_3844.{0} (aux_sym_1256.aux_sym_7932 p)} (N : AuxNs5727 M) {y z : M.F}
    (hy : N.AuxNs5301 y)
    (s : ℕ → (aux_sym_1256.aux_sym_7932 p)ˣ) (h : eventuallyFilterDef_6 p (fun D => auxDef_4375 (N.tor p D (s D)) • y) z) :
        z = y := by
  have fix : (fun D => auxDef_4375 (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => aux_sym_4249.AuxNs4096.aux_eq_lem_16080 fun a => AuxNs5727.aux_lem_17870 (hy a) _
  rw [fix] at h
  have const : eventuallyFilterDef_6 p (fun _ => y) y := ⟨0, .of_forall fun _ => aux_sym_7087.aux_sym_169 y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end AuxNs5140

open AuxNs5140 in
theorem aux_lem_13902 : AuxNs5140 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (wittMatrixFinsetDef s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [aux_eq_lem_474]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, h_step_1592, h_step_44887⟩ := hR.aux_sym_2624 E β hE
      have h := h_step_44887 (wittMatrixFinsetDef s t) a (t β) (of_finset_lem_37 s t)
      beta_reduce at h h_step_1592
      rw [ih, ← of_finset_lem_150 hβ] at h
      exact aux_eq_lem_11285 lim N (h_step_1592 a) _ h
  simpa [witt_matrix_eq_lem] using key Finset.univ

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs3212

def matrixDef_228 {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem det_eq_lem_25 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ)
    (c : R) :
    (matrixDef_228 α γ c).det = 1 := by
  have aux_sym_10077 : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold matrixDef_228
  rw [aux_sym_10077 α, aux_sym_10077 γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem eq_of_matrix_lem_199 {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = matrixDef_228 α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixDef_228, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply,
        Finset.sum_add_distrib,
      add_mul]
  · simp [matrixDef_228, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end AuxNs3212

theorem aux_lem_21084 : AuxNs3212 := by
  intro hN h_step_14193 hSB p _ _ W n ζ ξ κ hn hp hex h_step_39066 hT hU A σ _ _ _ _ Z w a α γ i χ aux_sym_8036 aux_sym_5944 hw h_step_21305
  rw [AuxNs3212.eq_of_matrix_lem_199]
  refine h_step_14193 hN p W n ζ ξ κ hn hp hex h_step_39066 hT
      (AuxNs3212.matrixDef_228 α γ ((p : AuxNs265 p) ^ i * χ)) a ?_ ?_ Z w aux_sym_5944 hw
  · rw [AuxNs3212.det_eq_lem_25 aux_sym_8036]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex h_step_39066 hT hU E a α γ i χ aux_sym_8036 hE h_step_21305

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end
