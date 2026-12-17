module

public import Proofs.Measure.MeasureGaloisNumberFieldIff5
public import Proofs.ZMod.RingHomZmod
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureMatrixRingHom4

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_10207.AuxNs3964.AuxNs6460.GaloisNumberFieldNs9
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833 aux_sym_9833.Field

theorem aux_lt_lem_358 {P : ℕ} (hP : 0 < P) : ∀ (n a b : ℕ), a < P ^ n → b < P ^ n →
    (∀ i < n, a / P ^ i % P = b / P ^ i % P) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have h0 := h 0 (Nat.succ_pos n)
    simp only [pow_zero, Nat.div_one] at h0
    have hq : a / P = b / P := by
      refine aux_lt_lem_358 hP n (a / P) (b / P) ?_ ?_ fun i hi => ?_
      · rw [Nat.div_lt_iff_lt_mul hP]; rwa [pow_succ] at ha
      · rw [Nat.div_lt_iff_lt_mul hP]; rwa [pow_succ] at hb
      · have := h (i + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod a P, ← Nat.div_add_mod b P, hq, h0]

theorem aux_eq_lem_16620 {P n i : ℕ} (a : ℕ) (hi : i < n) : a % P ^ n / P ^ i % P = a / P ^ i % P := by
  have e : P ^ n = P ^ i * P ^ (n - i) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self P (by omega : n - i ≠ 0))]

variable {D : Type} [Fintype D] [DecidableEq D]

def aux_sym_7883 (P r : ℕ) (x : aux_sym_8728 D (P ^ r)) : Fin r → aux_sym_8728 D P := fun i c => (((x c).val / P ^ (i : ℕ) : ℕ) : ZMod P)

theorem aux_bijective_lem_54 (P r : ℕ) [NeZero P] : Function.Bijective (aux_sym_7883 (D := D) P r) := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have : NeZero (P ^ r) := ⟨(pow_pos hP r).ne'⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => funext fun c => ZMod.val_injective _ ?_, ?_⟩
  · refine aux_lt_lem_358 hP r _ _ (ZMod.val_lt _) (ZMod.val_lt _) fun i hi => ?_
    have := congrFun (congrFun h ⟨i, hi⟩) c
    simp only [aux_sym_7883] at this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  · simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]

theorem aux_iff_lem_1088 {P : ℕ} (hP : 0 < P) (k a b : ℕ) :
    a % P ^ k = b % P ^ k ↔ ∀ i < k, a / P ^ i % P = b / P ^ i % P := by
  constructor
  · intro h i hi
    rw [← aux_eq_lem_16620 (P := P) a hi, ← aux_eq_lem_16620 (P := P) b hi, h]
  · intro h
    refine aux_lt_lem_358 hP k _ _ (Nat.mod_lt _ (pow_pos hP k)) (Nat.mod_lt _ (pow_pos hP k)) fun i hi => ?_
    rw [aux_eq_lem_16620 a hi, aux_eq_lem_16620 b hi]
    exact h i hi

end aux_sym_10207.AuxNs3964.AuxNs6460.GaloisNumberFieldNs9

namespace aux_sym_10207.AuxNs3964.AuxNs6460.GaloisNumberFieldNs9
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L}

def aux_sym_92 (F : E.AuxNs1635) (i : Fin F.S.r) : aux_sym_1797 → aux_sym_8728 E.w.D F.S.P :=
  fun ω => aux_sym_7883 F.S.P F.S.r (F.X.aux_sym_81 F.S.r ω) i

theorem aux_iff_lem_792 (F : E.AuxNs1635) (k : ℕ) (ω ω' : aux_sym_1797) :
    F.X.aux_sym_81 k ω = F.X.aux_sym_81 k ω' ↔ ∀ c, (F.X.aux_sym_1535 ω c).val % F.S.P ^ k = (F.X.aux_sym_1535 ω' c).val % F.S.P ^ k := by
  simp only [aux_sym_141.AuxNs5544.AuxNs4832.aux_sym_81, aux_sym_141.AuxNs5544.zmodDef_91, funext_iff]
  exact forall_congr' fun c => ZMod.natCast_eq_natCast_iff' _ _ _

theorem aux_iff_lem_836 (F : E.AuxNs1635) (i : Fin F.S.r) (ω ω' : aux_sym_1797) :
    aux_sym_92 F i ω = aux_sym_92 F i ω' ↔ ∀ c, (F.X.aux_sym_1535 ω c).val / F.S.P ^ (i : ℕ) % F.S.P =
      (F.X.aux_sym_1535 ω' c).val / F.S.P ^ (i : ℕ) % F.S.P := by
  simp only [aux_sym_92, aux_sym_7883, aux_sym_141.AuxNs5544.AuxNs4832.aux_sym_81, aux_sym_141.AuxNs5544.zmodDef_91, funext_iff, ZMod.val_natCast]
  refine forall_congr' fun c => ?_
  rw [ZMod.natCast_eq_natCast_iff', aux_eq_lem_16620 _ i.isLt, aux_eq_lem_16620 _ i.isLt]

theorem aux_lt_lem_808 (F : E.AuxNs1635) :
    ∃ 𝒦 : Set E.w.W.M.F, AuxNs938 𝒦 ∧ (∀ j < F.S.r, aux_sym_9505 E.w.W (F.X.aux_sym_81 (j + 1)) ∈ 𝒦) ∧
      aux_sym_9505 E.w.W F.X.V ∈ 𝒦 ∧ aux_sym_9505 E.w.W F.X.A ∈ 𝒦 := by
  classical
  have hP : 0 < F.S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  let e := (Equiv.ofBijective _ (aux_bijective_lem_54 (D := E.w.D) F.S.P F.S.r)).prodCongr
    (Equiv.refl (aux_sym_8728 E.w.D F.S.aux_sym_2654 × ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N (j + 1)))))
  have h_step_24235 : AuxNs2909 (fun ω => ((fun i => aux_sym_92 F i ω), F.X.V ω, F.X.A ω)) :=
    aux_sym_1069.aux_lem_17925 (aux_sym_141.AuxNs5544.AuxNs451.aux_lem_18522 F.X) e
  let Γ : Option (Option (Fin F.S.r)) → Type := fun o => match o with
    | none => aux_sym_8728 E.w.D F.S.aux_sym_2654
    | some none => ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N (j + 1)))
    | some (some _) => aux_sym_8728 E.w.D F.S.P
  have : ∀ o, Fintype (Γ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (aux_sym_8728 E.w.D F.S.aux_sym_2654))
    | some none => inferInstanceAs (Fintype ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N (j + 1))))
    | some (some _) => inferInstanceAs (Fintype (aux_sym_8728 E.w.D F.S.P))
  let X : ∀ o, aux_sym_1797 → Γ o := fun o => match o with
    | none => F.X.V
    | some none => F.X.A
    | some (some i) => aux_sym_92 F i
  let e2 : ((Fin F.S.r → aux_sym_8728 E.w.D F.S.P) × aux_sym_8728 E.w.D F.S.aux_sym_2654 × ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N (j + 1)))) ≃
      ∀ o, Γ o :=
    { toFun := fun t o => match o with
        | none => t.2.1
        | some none => t.2.2
        | some (some i) => t.1 i
      invFun := fun g => (fun i => g (some (some i)), g none, g (some none))
      left_inv := fun t => rfl
      right_inv := fun g => by funext o; rcases o with _ | _ | i <;> rfl }
  have hX : AuxNs2909 (fun ω o => X o ω) := by
    have h2 := aux_sym_1069.aux_lem_17925 h_step_24235 e2
    convert h2 using 1
    funext ω o
    rcases o with _ | _ | i <;> rfl
  obtain ⟨𝒦, h, hmem⟩ := MeasureGaloisNs136.aux_mem_lem_1835 (E := E) hX
  have hV : aux_sym_9505 E.w.W F.X.V ∈ 𝒦 := hmem none
  have hA : aux_sym_9505 E.w.W F.X.A ∈ 𝒦 := hmem (some none)
  have hD : ∀ i, aux_sym_9505 E.w.W (aux_sym_92 F i) ∈ 𝒦 := fun i => hmem (some (some i))
  have hE : AuxNs2909 (fun ω a => aux_sym_92 F a ω) :=
    ((aux_sym_3104 (E := fun ω a => aux_sym_92 F a ω) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 h_step_24235).1
  have key : ∀ j, j ≤ F.S.r → aux_sym_9505 E.w.W (F.X.aux_sym_81 j) ∈ 𝒦 := by
    intro j
    induction j with
    | zero =>
      intro _
      have e0 : aux_sym_9505 E.w.W (F.X.aux_sym_81 0) = aux_sym_9505 E.w.W (fun _ : aux_sym_1797 => ()) :=
        aux_eq_lem_12077 (fun ω ω' _ => (aux_iff_lem_792 F 0 ω ω').2 fun c => by simp [pow_zero, Nat.mod_one])
          (fun _ _ _ => rfl)
      rw [e0, aux_eq_zero_lem_579]
      exact h.zero
    | succ j ih =>
      intro hj
      have h_step_39101 : j < F.S.r := hj
      let aux_sym_4775 : Fin F.S.r := ⟨j, h_step_39101⟩
      have hI : aux_sym_4249.aux_sym_1256.Indep (F.X.aux_sym_81 j) (aux_sym_92 F aux_sym_4775) := by
        refine aux_lem_4968 hE (fun a : Fin F.S.r => (a : ℕ) < j) (fun ω ω' hω => ?_)
          (fun ω ω' hω => hω aux_sym_4775 (lt_irrefl j))
        refine (aux_iff_lem_792 F j ω ω').2 fun c => (aux_iff_lem_1088 hP j _ _).2 fun i hi => ?_
        exact (aux_iff_lem_836 F ⟨i, by omega⟩ ω ω').1 (hω ⟨i, by omega⟩ hi) c
      have aux_sym_2418 : aux_sym_9505 E.w.W (F.X.aux_sym_81 (j + 1)) = aux_sym_9505 E.w.W (aux_sym_352 (F.X.aux_sym_81 j) (aux_sym_92 F aux_sym_4775)) := by
        refine aux_eq_lem_12077 (fun ω ω' hω => ?_) (fun ω ω' hω => ?_)
        · have h_step_22505 : (F.X.aux_sym_81 j ω, aux_sym_92 F aux_sym_4775 ω) = (F.X.aux_sym_81 j ω', aux_sym_92 F aux_sym_4775 ω') := hω
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h_step_22505
          refine (aux_iff_lem_792 F (j + 1) ω ω').2 fun c => (aux_iff_lem_1088 hP (j + 1) _ _).2 fun i hi => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact (aux_iff_lem_1088 hP j _ _).1 ((aux_iff_lem_792 F j ω ω').1 h1 c) i hi
          · exact (aux_iff_lem_836 F aux_sym_4775 ω ω').1 h2 c
        · have hm := (aux_iff_lem_792 F (j + 1) ω ω').1 hω
          show (F.X.aux_sym_81 j ω, aux_sym_92 F aux_sym_4775 ω) = (F.X.aux_sym_81 j ω', aux_sym_92 F aux_sym_4775 ω')
          refine Prod.ext ((aux_iff_lem_792 F j ω ω').2 fun c => ?_) ((aux_iff_lem_836 F aux_sym_4775 ω ω').2 fun c => ?_)
          · exact (aux_iff_lem_1088 hP j _ _).2 fun i hi => (aux_iff_lem_1088 hP (j + 1) _ _).1 (hm c) i (by omega)
          · exact (aux_iff_lem_1088 hP (j + 1) _ _).1 (hm c) j (by omega)
      rw [aux_sym_2418, (aux_sym_9780 hI).1]
      exact h.box _ (ih (by omega)) _ (hD aux_sym_4775)
  exact ⟨𝒦, h, fun j hj => key (j + 1) hj, hV, hA⟩

end aux_sym_10207.AuxNs3964.AuxNs6460.GaloisNumberFieldNs9

end
