import Proofs.Topology.ZmodFilterDist2
import Proofs.WittVector.WittMatrixDet8

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs4909

variable {p : ℕ} [Fact p.Prime]

theorem dist_eq_lem_150 {L : Type*} [aux_sym_7861 L] (e : aux_sym_4249.AuxNs4096.AuxNs723 L) (x y : aux_sym_6440 L) :
    dist (e • x) (e • y) = dist x y :=
  aux_sym_6440.dist_eq_lem_48 _ _ _ (aux_sym_4249.AuxNs4096.AuxNs723.aux_sym_3973 e x y)

def aux_sym_11013 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) : Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d * (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem zmod_sum_eq_lem_8 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((aux_sym_11013 b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [aux_sym_11013, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem of_zmod_lem_127 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]
    {Y : A ⊕ B → aux_sym_1797 → ZMod q} (hY : AuxNs2909 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    AuxNs2909 fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (aux_sym_1256.aux_lem_30302 f hf)

theorem of_zmod_lem_254 {q : ℕ} [NeZero q] {E : aux_sym_1797 → ZMod q} (hE : AuxNs2909 E) : AuxNs2909 fun ω (_ : Unit) => E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (aux_sym_1256.aux_lem_30302 f hf)

theorem of_coeff_lem_14 {C : Type} (w : Matrix Unit C (AuxNs265 p)) (x : C) (h : (w () x).coeff 0 ≠ 0) : AuxNs564 w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem of_zmod_nnreal_lem_19 {W : aux_sym_1256.zmodPrimeDef_17 p} [NeZero p] {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}
    (rule : MatrixZmodNnrealStruct ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → aux_sym_1797 → ZMod (p ^ n)} (hY : AuxNs2909 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((aux_sym_11013 b l d).map (Int.cast : ℤ → AuxNs265 p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := of_zmod_lem_254 (of_zmod_lem_127 hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((aux_sym_11013 b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => zmod_sum_eq_lem_8 b l d (fun x => Y x ω) u
  have pull := rule.pull Y (aux_sym_11013 b l d) (1 : Matrix Unit Unit (AuxNs265 p)) a hY
    (by simpa only [zmod_sum_eq_lem_8] using hU)
    (of_coeff_lem_14 _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm

theorem le_of_zmod_lem_69 {q : ℕ} {U X X' : aux_sym_1797 → ZMod q} (hX : aux_sym_1256.Loc X) (hX' : aux_sym_1256.Loc X') (d : ℤ) :
    aux_sym_1256.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ aux_sym_1256.H fun ω => X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact aux_sym_1256.aux_le_lem_9674 ((hX.aux_sym_352 hX').aux_decl_1006 fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem dist_le_of_zmod_nnreal_lem_23 {W : aux_sym_1256.zmodPrimeDef_17 p} [NeZero p] {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : MatrixZmodNnrealStruct ζ ξ κ) (hz : ZmodDistNnrealStruct ζ κ κ₁ l) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → aux_sym_1797 → ZMod (p ^ n)} {V : B → aux_sym_1797 → ZMod (p ^ n)}
    (hY : AuxNs2909 fun ω α => Sum.elim Z V α ω) (hY' : AuxNs2909 fun ω α => Sum.elim Z' V α ω) (b : B) (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((aux_sym_11013 b k d).map (Int.cast : ℤ → AuxNs265 p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((aux_sym_11013 b k d).map (Int.cast : ℤ → AuxNs265 p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(aux_sym_1256.H fun ω => Z k ω - Z' k ω) := by
  rw [of_zmod_nnreal_lem_19 rule hY, of_zmod_nnreal_lem_19 rule hY']
  refine (hz.mod _ _ _ (of_zmod_lem_127 hY b k d) (of_zmod_lem_127 hY' b k d)).trans ?_
  have aux_sym_5944 : aux_sym_1256.Loc fun ω => Z k ω := hY.1.aux_decl_1006 fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : aux_sym_1256.Loc fun ω => Z' k ω := hY'.1.aux_decl_1006 fun ω ω' e => congrFun e (Sum.inl k)
  have hH := le_of_zmod_lem_69 (U := V b) aux_sym_5944 hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)

theorem aux_eq_lem_5179 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    aux_sym_9448 b k c (0 : aux_sym_1256.aux_sym_7932 p) = (aux_sym_11013 b k 0).map (Int.cast : ℤ → AuxNs265 p) := by
  ext u x
  rcases x with x | x <;> simp [aux_sym_9448, aux_sym_11013, Pi.single_apply]

theorem witt_matrix_eq_lem_3 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (aux_sym_1256.aux_sym_7932 p)ˣ) :
    aux_sym_4969 (Sum.inr b) t (aux_sym_9448 b k c (t : aux_sym_1256.aux_sym_7932 p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p) * (aux_sym_11013 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → AuxNs265 p) u x := by
  ext u x
  rcases x with x | x <;> simp [aux_sym_9448, aux_sym_11013, aux_sym_4969, Pi.single_apply] <;> split_ifs <;> simp [mul_comm]

end AuxNs4909

open AuxNs4909 AuxNs1313 in
theorem aux_lem_3366 : AuxNs4909 := by
  intro h_step_10567 p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' h_step_44887 b k c t j
  by_cases ht : t = 0
  · subst ht
    rw [aux_eq_lem_5179]
    exact dist_le_of_zmod_nnreal_lem_23 rule hz hY hY' b k 0 j
  set aux_sym_8463 : (aux_sym_1256.aux_sym_7932 p)ˣ := Units.mk0 t ht
  set r := (aux_sym_11013 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → AuxNs265 p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := h_step_44887 b
  have h_step_38439 : AuxNs564 (aux_sym_9448 b k c t) := of_coeff_lem_14 _ (Sum.inr b) (by simp [aux_sym_9448])
  have aux_sym_10077 : AuxNs564 r := of_coeff_lem_14 _ (Sum.inr b) (by simp [r, aux_sym_11013])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) := fun _ => aux_sym_8463.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → aux_sym_1797 → ZMod (p ^ n)}, (AuxNs2909 fun ω α => Y α ω) →
      ξ Y (aux_sym_4969 (Sum.inr b) aux_sym_8463 (aux_sym_9448 b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (aux_sym_8463 : aux_sym_1256.aux_sym_7932 p) from rfl, witt_matrix_eq_lem_3]
    exact rule.unit _ _ _ _ hY aux_sym_10077 hu
  set T := fun D => aux_sym_4249.AuxNs4096.auxDef_4375 (N.tor p D (auxDef_10369 D aux_sym_8463))
  have aux_sym_8479 : ∀ {Y : A ⊕ B → aux_sym_1797 → ZMod (p ^ n)}, (AuxNs2909 fun ω α => Y α ω) →
      matrixZmodDef_40 ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, aux_sym_7087 (T D • ξ Y (aux_sym_9448 b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (aux_sym_9448 b k c t) a aux_sym_8463 h_step_38439
  obtain ⟨c₁, h₁⟩ := aux_sym_8479 hY hN
  obtain ⟨c₂, h₂⟩ := aux_sym_8479 hY' hN'
  have h_step_34283 : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → aux_sym_7087 y y' e → dist y y' ≤ e :=
    fun y y' e he h => (h_step_10567 p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, h_step_41229, h_step_1551, h_step_2732, h_step_12007⟩ := (h₁.and (h₂.and ((eventually_filter_le_lem_107 (p := p) c₁ (half_pos hε)).and
    (eventually_filter_le_lem_107 (p := p) c₂ (half_pos hε))))).exists
  have d₁ := h_step_34283 _ _ _ (half_pos hε).le (h_step_41229.mono h_step_2732)
  have d₂ := h_step_34283 _ _ _ (half_pos hε).le (h_step_1551.mono h_step_12007)
  have bound := dist_le_of_zmod_nnreal_lem_23 rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← dist_eq_lem_150 (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (aux_sym_9448 b k c t) a) (ξ (Sum.elim Z V) r a) (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (aux_sym_9448 b k c t) a)]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
