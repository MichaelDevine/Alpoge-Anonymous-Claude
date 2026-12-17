import Proofs.WittVector.MeasureWittMatrix5

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs3101
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem aux_eq_lem_1872 {i : ℕ} (hi : i ≠ 0) {x y : AuxNs265 p} (h : (p : AuxNs265 p) ^ i ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg WittVector.constantCoeff hc
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hi, zero_mul,
      sub_eq_zero] at e
  exact e

theorem aux_lem_7400 {z : ℤ} (hz : ((z : AuxNs265 p)).coeff 0 ≠ 0) (N : ℕ) :
    IsUnit (z : ZMod (p ^ (N + 1))) := by
  have hz' : (z : aux_sym_7932 p) ≠ 0 := by
    have e : ((z : AuxNs265 p)).coeff 0 = (z : aux_sym_7932 p) :=
        map_intCast (WittVector.constantCoeff (p := p) (R := aux_sym_7932 p)) z
    rwa [e] at hz
  rw [aux_sym_1256.aux_sym_8872, aux_sym_1256.aux_sym_1611, pow_zero, Nat.div_one, ZMod.natCast_val,
    ZMod.cast_intCast (dvd_pow_self p N.succ_ne_zero)]
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hz' ((CharP.intCast_eq_zero_iff (aux_sym_7932 p) p z).2 h0)

theorem aux_lem_12961 {A : Type} [Fintype A] [DecidableEq A] {Z : A → aux_sym_1797 → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) :
    AuxNs2909 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (↑ha.unit⁻¹ * y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same,
        ← mul_assoc,
      ha.mul_val_inv, one_mul]⟩
  exact aux_sym_5944.comp (aux_sym_1256.aux_lem_30302 f hf)

theorem matrix_lem_148 : AuxNs564 (1 : Matrix Unit Unit (AuxNs265 p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem matrix_of_coeff_lem_2 {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → AuxNs265 p)
    (hr : (r a).coeff 0 ≠ 0) :
    AuxNs564 (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (AuxNs265 p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → AuxNs265 p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold AuxNs564
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply, hab,
        ite_false,
      WittVector.zero_coeff, mul_zero, add_zero] at ha
    exact (mul_eq_zero.1 ha).resolve_right hr
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {W : zmodPrimeDef_17 p} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}

theorem matrix_zmod_of_nnreal_lem_3 (F : MatrixZmodNnrealStruct ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → aux_sym_1797 → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n)))
    (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : AuxNs265 p)) d =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d aux_sym_5944 (aux_lem_12961 aux_sym_5944 L ha) matrix_lem_148
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (aux_lem_12961 aux_sym_5944 L ha)] at h
  rw [h]
  rfl

theorem matrix_of_zmod_lem_3 (F : MatrixZmodNnrealStruct ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → aux_sym_1797 → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (r s : A → AuxNs265 p) (hw : AuxNs564 (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) =
        ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i →
      (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
    fun q hq => Pi.single_eq_of_ne (fun e => hq ⟨(), by rw [e]; rfl⟩) _
  rw [F.sub Z _ i _ aux_sym_5944 hw hz]
  congr 1
  funext q
  rcases q with ⟨⟨⟩, k⟩
  by_cases e : k = j
  · subst e
    simp only [i, Pi.single_eq_same]
    exact Pi.single_eq_same (M := fun _ : Fin 2 × Fin n => ℝ≥0) ((0 : Fin 2), k) 1
  · simp [e, i]

theorem matrix_of_zmod_coeff_lem (F : MatrixZmodNnrealStruct ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → aux_sym_1797 → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) (r : A → AuxNs265 p) (hr : (r a).coeff 0 ≠ 0)
    (x : AuxNs265 p)
    {i : ℕ} (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => r + ((p : AuxNs265 p) ^ i * x) • Pi.single b 1)
        (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  have hr' : ((r + ((p : AuxNs265 p) ^ i * x) • Pi.single b 1 : A → AuxNs265 p) a).coeff 0 ≠ 0 := by
    simpa [Pi.single_apply, hab] using hr
  have h_step_21305 : ∀ k, aux_sym_5807 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + i) ≤
      aux_sym_5807 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold aux_sym_5807
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.aux_sym_4519 Z (Matrix.of ![r, Pi.single b 1]) _ 0 1 i x (by decide) aux_sym_5944
      (matrix_of_coeff_lem_2 hab r hr) h_step_21305
  have row : (Matrix.of ![r, Pi.single b 1]).updateRow 0
      ((Matrix.of ![r, Pi.single b 1]) 0 + ((p : AuxNs265 p) ^ i * x) •
          (Matrix.of ![r, Pi.single b 1]) 1) =
      Matrix.of ![r + ((p : AuxNs265 p) ^ i * x) • Pi.single b 1, Pi.single b 1] := by
    ext α l
    fin_cases α <;> simp
  rw [row] at sh
  rw [← matrix_of_zmod_lem_3 F aux_sym_5944 _ _ (matrix_of_coeff_lem_2 hab r hr), ← sh,
      matrix_of_zmod_lem_3 F aux_sym_5944 _ _ (matrix_of_coeff_lem_2 hab _ hr')]

theorem matrix_of_zmod_coeff_lem_2 (F : MatrixZmodNnrealStruct ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → aux_sym_1797 → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (w : A → AuxNs265 p) (r : A → ℤ) {k₀ : A}
    (hk₀ : (w k₀).coeff 0 ≠ 0) {i : ℕ}
    (hi : i ≠ 0) (hwr : ∀ k, (p : AuxNs265 p) ^ i ∣ w k - r k) (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ β => (r β : AuxNs265 p)) (Pi.single ((), j) 1) := by
  have hc : IsUnit (w k₀) := WittVector.isUnit_of_coeff_zero_ne_zero _ hk₀
  have hrc : ((r k₀ : AuxNs265 p)).coeff 0 = (w k₀).coeff 0 := (aux_eq_lem_1872 hi (hwr k₀)).symm
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : AuxNs265 p, w k₀ * v = 1 := ⟨_, hc.mul_val_inv⟩
  obtain ⟨u, h_step_24134⟩ : ∃ u : AuxNs265 p, u = (r k₀ : AuxNs265 p) * v := ⟨_, rfl⟩
  have huc : u * w k₀ = r k₀ := by rw [h_step_24134, mul_assoc, mul_comm v, aux_sym_6589, mul_one]
  have hu : IsUnit u := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero u fun h0 => hk₀ ?_
    have e := congrArg WittVector.constantCoeff huc
    rw [map_mul] at e
    change u.coeff 0 * (w k₀).coeff 0 = ((r k₀ : AuxNs265 p)).coeff 0 at e
    rw [h0, zero_mul, hrc] at e
    exact e.symm
  have hw : AuxNs564 (Matrix.of fun _ : Unit => w) :=
    linearIndependent_unique_iff.2 fun h => hk₀ (by simpa using congrFun h k₀)
  have scale : ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) :=
    F.unit Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) (fun _ => u) aux_sym_5944 hw fun _ => hu
  rw [← scale]
  have hd : ∀ k, (p : AuxNs265 p) ^ i ∣ (r k : AuxNs265 p) - u * w k := by
    intro k
    have e : (r k : AuxNs265 p) - u * w k = -(w k - r k) + (w k₀ - r k₀) * v * w k := by
      linear_combination (-(w k)) * h_step_24134 + (-(w k)) * aux_sym_6589
    rw [e]
    exact (hwr k).neg_right.add (((hwr k₀).mul_right _).mul_right _)
  choose y hy using hd
  obtain ⟨x, hx⟩ : ∃ x : A → AuxNs265 p, x = fun k => if k = k₀ then 0 else y k := ⟨_, rfl⟩
  have hx₀ : x k₀ = 0 := by simp [hx]
  have h_step_49165 : (u * w k₀).coeff 0 ≠ 0 := by
    rw [huc, hrc]
    exact hk₀
  have step : ∀ T : Finset A, ξ Z (Matrix.of fun _ : Unit =>
      (fun k => u * w k) + ∑ b ∈ T, ((p : AuxNs265 p) ^ i * x b) • Pi.single b 1)
          (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert b T h_step_6004 ih =>
      rw [Finset.sum_insert h_step_6004, add_left_comm, add_comm (((p : AuxNs265 p) ^ i * x b) • Pi.single b 1)]
      by_cases hb : b = k₀
      · subst hb
        rw [hx₀, mul_zero, zero_smul, add_zero, ih]
      · have zero : (∑ b' ∈ T, ((p : AuxNs265 p) ^ i * x b') • (Pi.single b' 1 : A → AuxNs265 p))
            k₀ = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun b' _ => ?_
          by_cases e : b' = k₀
          · subst e
            simp [hx₀]
          · simp [Ne.symm e]
        rw [matrix_of_zmod_coeff_lem F aux_sym_5944 (Ne.symm hb) _
            (by rw [Pi.add_apply, zero, add_zero]; exact h_step_49165) _ j hj, ih]
  rw [← step Finset.univ]
  congr 2
  funext _ k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hk : k = k₀
  · subst hk
    rw [hx₀, mul_zero, add_zero]
    exact huc
  · rw [show x k = y k by simp [hx, hk], ← hy k]
    ring

end Rule

theorem zmod_sum_eq_lem_7 {A : Type} [Fintype A] {j N : ℕ} (h : j ≤ N) (L : A → ℤ) (Z : A → ZMod (p ^ N)) :
    aux_sym_1256.aux_sym_27 p j (∑ β, (L β : ZMod (p ^ N)) * Z β) = ∑ β,
        (L β : ZMod (p ^ j)) * aux_sym_1256.aux_sym_27 p j (Z β) := by
  simp only [aux_sym_1256.zmod_eq_lem_170 h, map_sum, map_mul, map_intCast]

section Dense
variable [NeZero p] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} (S : aux_sym_10109 D) (U : Set ℝ) [W.IsDense]

theorem of_zmod_lem_176 (hγ : aux_sym_8188 p (aux_sym_9676 U)) {m o : ℕ} (ho : o < m + 1) {L : aux_sym_1797 → ZMod (p ^ (m + 1))}
    (hL : AuxNs2909 fun ω (_ : Unit) => L ω) :
    S.aux_sym_113 (aux_sym_9676 U) (o + 1) (fun _ : Unit => fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (L ω))
        (Pi.single ((), Fin.last o) 1) =
      S.aux_sym_113 (aux_sym_9676 U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : AuxNs2909 fun ω (_ : Unit) => aux_sym_1256.aux_sym_27 p (o + 1) (L ω) :=
    of_zmod_lem_24 hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.aux_lem_3686 hγ hL', S.aux_lem_3686 hγ hL, Fin.val_last]
  rw [← S.aux_eq_lem_2411 (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end AuxNs3101

open AuxNs3101 in
theorem aux_lem_31614 : AuxNs3101 := by
  intro p _ _ W _ D S U lam m _ _ ok o ho ξ aux_sym_444 hξ h_step_26704 A _ _ Z w aux_sym_5944 hw hr
  choose r hr using hr
  obtain ⟨k₀, hk₀⟩ : ∃ k, (w () k).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact (linearIndependent_unique_iff.1 hw) (funext fun k => h k)
  have hrk : ((r k₀ : AuxNs265 p)).coeff 0 ≠ 0 := by
    rwa [← aux_eq_lem_1872 (Nat.succ_ne_zero o) (hr k₀)]
  have hZ' : AuxNs2909 fun ω α => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω) :=
    of_zmod_lem_24 aux_sym_5944 (k := fun _ => o + 1) fun _ => by omega
  have low := h_step_26704.1.1.congr (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω)) w
      (Matrix.of fun _ β => (r β : AuxNs265 p))
    (Pi.single ((), Fin.last o) 1) hZ' hw fun _ l => hr l
  have h1 := low.trans (matrix_zmod_of_nnreal_lem_3 h_step_26704.2 hZ' r (aux_lem_7400 hrk o) _)
  have h2 := (matrix_of_zmod_coeff_lem_2 hξ.2 aux_sym_5944 (w ()) r hk₀ (Nat.succ_ne_zero o) hr ⟨o, ho⟩ (by simp)).trans
    (matrix_zmod_of_nnreal_lem_3 hξ.2 aux_sym_5944 r (aux_lem_7400 hrk m) _)
  have e : (fun ω => ∑ β, (r β : ZMod (p ^ (o + 1))) * aux_sym_1256.aux_sym_27 p (o + 1) (Z β ω)) =
      fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (∑ β, (r β : ZMod (p ^ (m + 1))) * Z β ω) :=
    funext fun ω => (zmod_sum_eq_lem_7 (by omega) r fun β => Z β ω).symm
  rw [e] at h1
  exact h1.trans ((of_zmod_lem_176 S U ok.pf ho (aux_lem_12961 aux_sym_5944 r (aux_lem_7400 hrk m))).trans h2.symm)

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs2604

variable {p : ℕ}

def auxDef_8029 : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

@[simp] theorem aux_eq_zero_lem_1161 : auxDef_8029 false = 0 := rfl

@[simp] theorem aux_eq_lem_5827 : auxDef_8029 true = 1 := rfl

theorem aux_eq_lem_200 {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • aux_sym_253 (auxDef_8029 k) : aux_sym_7019 p m) =
        aux_sym_253 (auxDef_8029 l) := by
  cases l <;> simp

theorem sum_lem_78 {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => aux_sym_4243 ι (aux_sym_253 (auxDef_8029 k) : aux_sym_7019 p m)) l
      (aux_sym_4243 ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • aux_sym_253 (auxDef_8029 k) :
               aux_sym_7019 p m)) =
      zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p m)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [zmodDef_166, Function.update]

theorem aux_lem_24697 [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    AuxNs2909 (fun ω b => zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p m)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω) := by
  have h := (aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p m) 2).comp
    (aux_sym_1256.aux_lem_18682 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [zmodDef_166, aux_sym_1256.aux_sym_53, Equiv.arrowCongr, finTwoEquiv]

variable [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem eq_of_nnreal_lem_246 (S : aux_sym_10109 D) {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ)
    {u : aux_sym_7019 p m}
    (hu : auxDef_11798 u) : S.aux_sym_10683 γ lam ι (aux_sym_251 u) = S.G γ (m + 1) (m + 1) (aux_sym_4243 ι u) := by
  rw [show aux_sym_251 u = aux_decl_292 u (m + 1) from (aux_eq_lem_2083 u).symm, S.aux_eq_lem_9022 (aux_lem_21026 _ _), S.aux_eq_lem_15536 hγ hu le_rfl]

end AuxNs2604

open AuxNs2604 in
theorem aux_lem_17958 : AuxNs2604 := by
  intro h_step_29546 hz p _ _ W _ D S U lam m hU hI ok o ho ξ aux_sym_444 ι aux_sym_10208 hξ h_step_26704 h_step_23599 h_step_32633 hunif
  classical
  have aux_sym_8036 : ∀ a b, aux_sym_6593 p a ι 1 ≠ aux_sym_6593 p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)
  have h_step_37252 : aux_sym_1256.AuxNs2909 aux_sym_10208 := by
    have := (aux_sym_1256.aux_iff_lem_1763.1 hunif).1 false
    convert this using 1
    funext ω
    simp [zmodDef_166]
  obtain ⟨I, hI1, h_step_6395⟩ := h_step_32633
  obtain ⟨h, h_step_55918, hh⟩ := aux_sym_1256.conj (Z := aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p m)) (Z' := aux_sym_10208)
      (I := insert (aux_sym_6593 p m ι 0) I)
    (of_finset_lem_47 (Finset.mem_insert_self _ _))
        (h_step_6395.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (aux_sym_1256.aux_sym_1069.aux_lem_22646 (aux_lem_10788 aux_lem_29658) h_step_37252)
  have aux_sym_1538 : Disjoint ({aux_sym_6593 p m ι 1} : Finset aux_sym_247) (insert (aux_sym_6593 p m ι 0) I) := by
    simp [hI1, aux_sym_8036]
  have hX : aux_sym_1256.aux_decl_574 h X = X :=
    aux_sym_1256.Renaming.eq_of_finset_lem_117 h_step_55918 aux_sym_1538.symm (of_finset_lem_47 (Finset.mem_singleton_self _))
  obtain ⟨N, hN, aux_sym_10764, hdn⟩ := hξ.1.2 ι auxDef_8029 true (fun k => if k = true then 1 else 0) (by simp)
  rw [sum_lem_78] at hN
  have hM := h_step_29546 p W (m + 1) (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) ξ _ true N h (aux_lem_24697 ι)
    (fun a => (S.aux_sym_9699 ok.pf ok.le).aux_sym_2144 _ a h (aux_lem_24697 ι))
        (fun w a hw => hξ.2.aux_sym_2144 _ w a h (aux_lem_24697 ι) hw) hN
  have heq : (fun α => aux_sym_1256.aux_decl_574 h (zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p m)) X 0 α)) =
      zmodDef_166 aux_sym_10208 X 0 := by
    funext b ω
    cases b
    · simpa [zmodDef_166] using congrFun hh ω
    · simpa [zmodDef_166] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨AuxNs5727.map (W.fld_1840 h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [aux_sym_10764, aux_eq_lem_200, aux_eq_lem_5827, eq_of_nnreal_lem_246 S ok.pf lam ι aux_lem_29658,
      (S.aux_sym_10068 ok.pf le_rfl).eqv h _ (aux_lem_10788 aux_lem_29658)]
    exact congrArg _ hX
  · change h • N.aux_sym_9054 = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ h_step_55918 aux_sym_1538
  have h_step_43590 : aux_sym_1256.AuxNs2909 fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (X ω) := by
    have := (aux_sym_1256.aux_iff_lem_1763.1 (of_zmod_lem_24 hunif
        (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [zmodDef_166] using this
  obtain ⟨h', h_step_5036, hh'⟩ := aux_sym_1256.conj (Z := aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o))
      (Z' := fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (X ω))
    (I := {aux_sym_6593 p o ι 1, aux_sym_6593 p m ι 1}) (of_finset_lem_47 (by simp))
    (fun x y hxy => congrArg (aux_sym_1256.aux_sym_27 p (o + 1))
        (of_finset_lem_47 (I := {aux_sym_6593 p o ι 1, aux_sym_6593 p m ι 1}) (by simp) hxy))
    (aux_sym_1256.aux_sym_1069.aux_lem_22646 (aux_lem_10788 aux_lem_29658) h_step_43590)
  have aux_sym_5488 : Disjoint ({aux_sym_6593 p o ι 0} : Finset aux_sym_247) {aux_sym_6593 p o ι 1, aux_sym_6593 p m ι 1} := by
    simp [fun a b => (aux_sym_8036 a b).symm]
  have h_step_4308 : aux_sym_1256.aux_decl_574 h' (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) = aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) :=
    aux_sym_1256.Renaming.eq_of_finset_lem_117 h_step_5036 aux_sym_5488.symm (of_finset_lem_47 (Finset.mem_singleton_self _))
  obtain ⟨N', hN', h_step_46294, h_step_40595⟩ := h_step_26704.1.2 ι auxDef_8029 false (fun k => if k = false then 1 else 0)
      (by simp)
  rw [sum_lem_78] at hN'
  have hM' := h_step_29546 p W (o + 1) (S.aux_sym_113 (aux_sym_9676 U) (o + 1)) aux_sym_444 _ false N' h' (aux_lem_24697 ι)
    (fun a => (S.aux_sym_9699 ok.pf ok.le).aux_sym_2144 _ a h' (aux_lem_24697 ι))
    (fun w a hw => h_step_26704.2.aux_sym_2144 _ w a h' (aux_lem_24697 ι) hw) hN'
  have heq' : (fun α => aux_sym_1256.aux_decl_574 h'
      (zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0 α)) =
      fun b ω => aux_sym_1256.aux_sym_27 p (o + 1) (zmodDef_166 aux_sym_10208 X 0 b ω) := by
    funext b ω
    cases b
    · simpa [zmodDef_166] using (congrFun h_step_4308 ω).trans (congrFun h_step_23599 ω).symm
    · simpa [zmodDef_166] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨AuxNs5727.map (W.fld_1840 h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [h_step_46294, aux_eq_lem_200, aux_eq_zero_lem_1161, eq_of_nnreal_lem_246 S ok.pf lam ι aux_lem_29658,
      (S.aux_sym_10068 ok.pf le_rfl).eqv h' _ (aux_lem_10788 aux_lem_29658), h_step_4308]
  · change h' • N'.aux_sym_9054 = _
    rw [h_step_40595]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ h_step_5036 aux_sym_5488

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end
