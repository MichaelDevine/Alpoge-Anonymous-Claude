module

public import Proofs.Measure.MeasureGaloisNumberField155
public import Proofs.Metric.ZmodPrimeDistLe13
public import Proofs.General.NnrealListEq
public import Proofs.ZMod.ZmodPrimeNnrealEq11
public import Proofs.Metric.ZmodDistLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs5805.MeasureGaloisNs10

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_bijective_lem_4 {R : Type*} [CommRing R] [Finite R] (r : ℕ) (s : R) :
    Function.Bijective (AuxNs829.aux_sym_8814 (r := r) s) := by
  have hu : IsUnit (AuxNs829.matrixDef_314 r s) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp [AuxNs829.matrixDef_314]
    · intro i l hli
      simp [AuxNs829.matrixDef_314, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]
  have hs : Function.Surjective (AuxNs829.matrixDef_314 r s).mulVec := Matrix.mulVec_surjective_iff_isUnit.2 hu
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem eq_of_nnreal_lem_285 {K : Type} [Field K] (W : AuxStruct53 K) (B : Fin (0 + 1) → aux_sym_788) (ϱ : ℝ≥0)
    (y : W.M.F) : aux_sym_10207.AuxNs214.nnrealListDef W B ϱ y = aux_sym_10207.AuxNs214.aux_sym_314 W (B 0) ϱ y := by
  first | rfl | simp [aux_sym_10207.AuxNs214.nnrealListDef, List.finRange_succ] | simp [aux_sym_10207.AuxNs214.nnrealListDef]

def aux_sym_2044 (κ : Type) (r : ℕ) (D γ : Type) : (κ × Fin (r + 1) → D → γ) ≃ (Fin 1 × κ → Fin (r + 1) × D → γ) where
  toFun f x aux_sym_6083 := f (x.2, aux_sym_6083.1) aux_sym_6083.2
  invFun g ν j := g (0, ν.1) (ν.2, j)
  left_inv f := rfl
  right_inv g := by
    funext x aux_sym_6083
    rcases x with ⟨a, k⟩
    rw [Fin.fin_one_eq_zero a]

theorem zmod_dist_le_of_nnreal_lem_12 {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (h_step_19041 : q₃ = q₂ * m)
    (hcard : (Fintype.card (κ × Fin (r + 1) × w.D) : ℝ) ≤ S) (h_step_34892 : aux_sym_6058 ω S n q₂)
    (h_step_12836 : AuxNs2627 ω S n fun _ : κ × Fin (r + 1) × w.D => q₃) (v : ℤ)
    (Z : κ × Fin (r + 1) → aux_sym_1797 → aux_sym_8728 w.D q₂) (U : κ × Fin (r + 1) → aux_sym_1797 → aux_sym_8728 w.D m)
    (hZU : AuxNs2909 (aux_sym_352 (fun o ν => Z ν o) fun o ν => U ν o)) (aux_sym_8534 : aux_sym_788) (h_step_23733 : aux_sym_8534.Is fun o ν => U ν o)
    (hoff : aux_sym_8534.auxDef_7216 fun o ν => Z ν o) {P : Nat.Primes} (hP : P ∈ ω.S)
    (F₀ : κ × Fin (r + 1) → aux_sym_1797 → w.D → ZMod ((P : ℕ) ^ n))
    (Q : κ × Fin (r + 1) → aux_sym_1797 → w.D → Fin (q₂ / (P : ℕ) ^ n))
    (h_step_7463 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o))
    (hX : ∀ x j, aux_sym_297 (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂)
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ ν : κ × Fin (r + 1) × w.D, aux_sym_9833.AuxNs5949 n (A ν.1 ν.2.1)) (ϱ : ℝ≥0)
    (h_step_1873 : (ϱ : ℝ) ≤ S) (h_step_2350 : ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ)
    (ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → aux_sym_8728 w.D m) → ZMod ((P : ℕ) ^ n)) :
    dist (aux_sym_314 (w.A.res P) aux_sym_8534 ϱ (w.aux_sym_345.aux_decl_413 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1)
        (fun (ν : κ × Fin (r + 1) × w.D) o =>
          AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)))
      (w.aux_sym_345.aux_decl_413 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1)) ≤
      6 * S ^ (-13 : ℝ) := by
  classical
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.pos.ne'⟩
  haveI := (w.core P).dense
  let aux_sym_8294 : (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.ofBijective _ (aux_bijective_lem_4 r (v : ZMod ((P : ℕ) ^ n)))
  let aux_sym_9152 : (Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f aux_sym_6083 => aux_sym_8294 (fun l => f (l, aux_sym_6083.2)) aux_sym_6083.1
      invFun := fun f aux_sym_6083 => aux_sym_8294.symm (fun l => f (l, aux_sym_6083.2)) aux_sym_6083.1
      left_inv := fun f => by funext aux_sym_6083; simp
      right_inv := fun f => by funext aux_sym_6083; simp }
  let aux_sym_7771 : (κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) ≃ (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f ν => aux_sym_8294 (fun l => f (ν.1, l) ν.2.2) ν.2.1
      invFun := fun g ν j => aux_sym_8294.symm (fun i => g (ν.1, i, j)) ν.2
      left_inv := fun f => by funext ν j; simp
      right_inv := fun g => by funext ν; simp }
  let Ψ : (κ × Fin (r + 1) → aux_sym_8728 w.D m) → κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) := fun t ν => ψ ν t
  let e : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) ≃ κ × Fin (r + 1) × w.D :=
    { toFun := fun i => (i.1.2, i.2.1, i.2.2)
      invFun := fun ν => ((0, ν.1), (ν.2.1, ν.2.2))
      left_inv := by
        rintro ⟨⟨a, k⟩, l, j⟩
        rw [Fin.fin_one_eq_zero a]
      right_inv := fun _ => rfl }
  let X : Fin (0 + 1) × κ → aux_sym_1797 → Fin (r + 1) × w.D → ZMod q₂ := fun x o aux_sym_6083 => Z (x.2, aux_sym_6083.1) o aux_sym_6083.2
  let T : aux_sym_1797 → (κ × Fin (r + 1) → aux_sym_8728 w.D m) := fun o ν => U ν o
  let h_step_41169 : Fin (0 + 1) × κ → aux_sym_1797 → Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) :=
    fun x o aux_sym_6083 => F₀ (x.2, aux_sym_6083.1) o aux_sym_6083.2
  let Q' : Fin (0 + 1) × κ → aux_sym_1797 → Fin (r + 1) × w.D → Fin (q₂ / (P : ℕ) ^ n) :=
    fun x o aux_sym_6083 => Q (x.2, aux_sym_6083.1) o aux_sym_6083.2
  let A' : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ℕ → ℝ → ℝ≥0 := fun i => A i.1.2 i.2.1
  let φ' : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → (κ × Fin (r + 1) → aux_sym_8728 w.D m) →
      ((Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ZMod ((P : ℕ) ^ n)) →
      (Fin (0 + 1) × κ → Fin (r + 1) × w.D → Fin (q₂ / (P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n) :=
    fun i t _ _ => ψ (e i) t
  have h_step_23698 : Loc T := hZU.1.comp Prod.snd
  have hU' : AuxNs2909 (aux_sym_352 (fun o x => X x o) T) := by
    have h := aux_sym_1069.aux_lem_17925 hZU ((aux_sym_2044 κ r w.D (ZMod q₂)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  have h_step_18449 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o x => h_step_41169 x o) fun o x => Q' x o) T) := by
    have h := aux_sym_1069.aux_lem_17925 h_step_7463
      (((aux_sym_2044 κ r w.D _).prodCongr (aux_sym_2044 κ r w.D _)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  have h_step_24792 : (Fintype.card ((Fin (0 + 1) × κ) × (Fin (r + 1) × w.D)) : ℝ) ≤ S := by
    rw [Fintype.card_congr e]
    exact hcard
  have h_step_47210 : H (aux_sym_352 (fun o x => X x o) T) ≤ S ^ 2 := by
    refine (aux_sym_9833.log_card_le_lem_38 hU'.1).trans ?_
    have h_step_7475 : Fintype.card ((Fin (0 + 1) × κ → Fin (r + 1) × w.D → ZMod q₂) × (κ × Fin (r + 1) → aux_sym_8728 w.D m)) =
        q₃ ^ Fintype.card (κ × Fin (r + 1) × w.D) := by
      rw [h_step_19041]
      simp only [aux_sym_8728, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      ring
    rw [h_step_7475, Nat.cast_pow, Real.log_pow]
    have h_step_17229 : 0 ≤ Real.log (q₃ : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    by_cases aux_sym_8036 : Nonempty (κ × Fin (r + 1) × w.D)
    · have hl : Real.log (q₃ : ℝ) ≤ S := (h_step_12836 aux_sym_8036.some).1
      calc (Fintype.card (κ × Fin (r + 1) × w.D) : ℝ) * Real.log q₃ ≤ S * S :=
            mul_le_mul hcard hl h_step_17229 (by linarith)
        _ = S ^ 2 := by ring
    · rw [Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 aux_sym_8036)]
      simp only [Nat.cast_zero, zero_mul]
      positivity
  have hB' : ∀ l : Fin (0 + 1), aux_sym_8534.Is (aux_sym_352 T fun o (x : {x : Fin (0 + 1) × κ // x.1 < l}) => X x o) := by
    intro l
    unfold aux_sym_788.Is at h_step_23733 ⊢
    rw [← h_step_23733]
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      exact congrArg Prod.fst h
    · intro h
      refine Prod.ext h (funext fun x => absurd x.2 ?_)
      have h1 : x.1.1 = l := Fin.ext (by have := x.1.1.isLt; have := l.isLt; omega)
      rw [h1]
      exact lt_irrefl _
  have h_step_18213 : ∀ l : Fin (0 + 1), aux_sym_8534.auxDef_7216 fun o (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) => X x o := by
    intro l
    refine ⟨hoff.1.comp (fun z (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) (aux_sym_6083 : Fin (r + 1) × w.D) =>
      z (x.1.2, aux_sym_6083.1) aux_sym_6083.2), fun a b hab => ?_⟩
    have h := hoff.2 hab
    rw [Setoid.ker_def] at h ⊢
    exact congrArg (fun z (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) (aux_sym_6083 : Fin (r + 1) × w.D) =>
      z (x.1.2, aux_sym_6083.1) aux_sym_6083.2) h
  have h_step_20283 := zmod_dist_le_of_nnreal_lem_10 (w.aux_sym_345.sys P h7) hS (h_step_34892 P hP) h_step_24792 X hU' h_step_47210 (fun _ => aux_sym_8534) hB' h_step_18213
    h_step_41169 Q' h_step_18449 (fun x j => hX (x.2, j.1) j.2) aux_sym_9152 A' (fun i => hA (e i)) ϱ h_step_1873 (fun i μ _ => h_step_2350 (e i) μ)
    (fun _ => 1) φ' (fun _ _ _ _ _ _ _ _ => rfl)
  rw [eq_of_nnreal_lem_285] at h_step_20283
  simp only [Units.val_one, one_mul] at h_step_20283
  have h_step_14909 : ∀ E : aux_sym_1797 → (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ZMod ((P : ℕ) ^ n),
      w.aux_sym_345.aux_decl_413 P n A' (fun i o => E o i) = (w.aux_sym_345.core P).aux_decl_62 (aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n A' E) := by
    intro E
    simp only [aux_sym_9833.AuxNs1686.aux_decl_413, aux_sym_9833.Cone.aux_decl_413, aux_sym_9833.eq_of_finset_lem_235]
    congr 1
    funext i
    simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7]
  have h_step_19440 : AuxNs2909 fun o (ν : κ × Fin (r + 1) × w.D) =>
      AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 :=
    aux_sym_1069.aux_lem_17925 h_step_7463.aux_decl_90.aux_decl_90 aux_sym_7771
  have h_step_20401 : AuxNs2909 fun o (ν : κ × Fin (r + 1) × w.D) =>
      AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o := by
    let Φ : ((κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
        (κ × Fin (r + 1) → aux_sym_8728 w.D m) ≃
        ((κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
        (κ × Fin (r + 1) → aux_sym_8728 w.D m) :=
      { toFun := fun z => ((aux_sym_7771 z.1.1 + Ψ z.2, z.1.2), z.2)
        invFun := fun z => ((aux_sym_7771.symm (z.1.1 - Ψ z.2), z.1.2), z.2)
        left_inv := fun z => by simp
        right_inv := fun z => by simp }
    have h := aux_sym_1069.aux_lem_17925 h_step_7463 Φ
    have h2 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o (ν : κ × Fin (r + 1) × w.D) =>
        AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)
        fun o x => Q x o) T) := by
      convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
    exact h2.aux_decl_90.aux_decl_90
  have L1 : w.aux_sym_345.aux_decl_413 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
        AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o) =
      (w.aux_sym_345.core P).aux_decl_62 (aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n A' fun o i =>
        aux_sym_9152 (h_step_41169 i.1 o) i.2 + φ' i (T o) (fun j => aux_sym_9152 (h_step_41169 j.1 o) j.2) fun x => Q' x o) := by
    rw [← aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_17 w.aux_sym_345 P n e hA h_step_20401]
    exact h_step_14909 (fun o i =>
        aux_sym_9152 (h_step_41169 i.1 o) i.2 + φ' i (T o) (fun j => aux_sym_9152 (h_step_41169 j.1 o) j.2) fun x => Q' x o)
  have L2 : w.aux_sym_345.aux_decl_413 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
        AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1) =
      (w.aux_sym_345.core P).aux_decl_62 (aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n A' fun o i => aux_sym_9152 (h_step_41169 i.1 o) i.2) := by
    rw [← aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_17 w.aux_sym_345 P n e hA h_step_19440]
    exact h_step_14909 (fun o i => aux_sym_9152 (h_step_41169 i.1 o) i.2)
  rw [L1, L2]
  show dist (aux_sym_314 (w.aux_sym_345.A.res P) aux_sym_8534 ϱ _) _ ≤ _
  rw [← NnrealListNs.eq_of_nnreal_lem_361 (w.aux_sym_345.core P) h_step_23733 h_step_23698 ϱ, (w.aux_sym_345.core P).aux_lem_6748.dist_eq]
  exact h_step_20283.trans_eq (by norm_num)

end aux_sym_10207.AuxNs214.AuxNs5805.MeasureGaloisNs10
