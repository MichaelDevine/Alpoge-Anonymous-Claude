import Proofs.WittVector.WittMatrixDet10

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs2131
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n : ℕ}

theorem of_zmod_lem_203 {A : Type} [Fintype A] [DecidableEq A] {Z : A → aux_sym_1797 → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    AuxNs2909 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact aux_sym_5944.comp (aux_sym_1256.aux_lem_30302 f hf)

theorem matrix_lem_148 : AuxNs564 (1 : Matrix Unit Unit (AuxNs265 p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem matrix_lem_80 {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → AuxNs265 p) (hr : r a = 1) :
    AuxNs564 (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (AuxNs265 p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → AuxNs265 p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold AuxNs564
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by simpa [hr, Pi.single_apply, hab] using ha
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}

theorem matrix_zmod_of_nnreal_lem_3 (F : MatrixZmodNnrealStruct ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → aux_sym_1797 → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : AuxNs265 p)) d = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d aux_sym_5944 (of_zmod_lem_203 aux_sym_5944 L ha) matrix_lem_148
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (of_zmod_lem_203 aux_sym_5944 L ha)] at h
  rw [h]
  rfl

theorem matrix_of_zmod_lem_3 (F : MatrixZmodNnrealStruct ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → aux_sym_1797 → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (r s : A → AuxNs265 p) (hw : AuxNs564 (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) = ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i → (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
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

theorem eq_of_witt_matrix_lem_7 (F : MatrixZmodNnrealStruct ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → aux_sym_1797 → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} {t : aux_sym_7932 p} (w : Matrix Unit A (AuxNs265 p))
    (ha : w () a = 1) (hb : w () b = (p : AuxNs265 p) ^ c * WittVector.teichmuller p t)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) (j : Fin n) (hj : (j : ℕ) < c) :
    ξ Z w (Pi.single ((), j) 1) = ζ (fun _ : Unit => Z a) (Pi.single ((), j) 1) := by
  have fr := matrix_lem_80 hab (w ()) ha
  have fr' := matrix_lem_80 (p := p) hab (Pi.single a 1) (by simp)
  have hw : w = Matrix.of fun _ : Unit => w () := by
    ext u l
    rfl
  have h_step_21305 : ∀ k, aux_sym_5807 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + c) ≤
      aux_sym_5807 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold aux_sym_5807
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.aux_sym_4519 Z (Matrix.of ![w (), Pi.single b 1]) _ 0 1 c (-WittVector.teichmuller p t) (by decide) aux_sym_5944 fr h_step_21305
  have row : (Matrix.of ![w (), Pi.single b 1]).updateRow 0
      ((Matrix.of ![w (), Pi.single b 1]) 0 + ((p : AuxNs265 p) ^ c * -WittVector.teichmuller p t) •
        (Matrix.of ![w (), Pi.single b 1]) 1) = Matrix.of ![Pi.single a 1, Pi.single b 1] := by
    ext α l
    fin_cases α
    · simp only [Matrix.updateRow_self, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases la : l = a
      · subst la
        simp [ha, hab]
      by_cases lb : l = b
      · subst lb
        simp [hb, la]
      · simp [h0 l la lb, la, lb]
    · simp
  rw [row] at sh
  rw [hw, ← matrix_of_zmod_lem_3 F aux_sym_5944 _ _ fr, ← sh, matrix_of_zmod_lem_3 F aux_sym_5944 _ _ fr']
  have e : (Matrix.of fun _ : Unit => (Pi.single a 1 : A → AuxNs265 p)) =
      Matrix.of fun _ β => (((Pi.single a (1 : ℤ) : A → ℤ) β : ℤ) : AuxNs265 p) := by
    ext u l
    by_cases la : l = a
    · subst la
      simp
    · simp [la]
  rw [e, matrix_zmod_of_nnreal_lem_3 F aux_sym_5944 _ (a := a) (by simp)]
  congr 2
  funext u ω
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem zmod_sum_of_witt_lem (F : MatrixZmodNnrealStruct ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → aux_sym_1797 → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} (u : (aux_sym_7932 p)ˣ) (w : Matrix Unit A (AuxNs265 p))
    (ha : w () a = 1) (hb : w () b = (p : AuxNs265 p) ^ c * WittVector.teichmuller p (u : aux_sym_7932 p))
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) {N : AuxNs5727 W.M} (hN : matrixZmodDef_40 ζ ξ Z b N) (d : Unit × Fin n → ℝ≥0) :
    eventuallyFilterDef_6 p (fun D => auxDef_4375 (N.tor p D (auxDef_10369 D u)) •
        ζ (fun _ : Unit => fun ω => ∑ β, ((Pi.single a 1 + p ^ c • Pi.single b 1 : A → ℤ) β : ZMod (p ^ n)) * Z β ω) d)
      (ξ Z w d) := by
  set L : A → ℤ := Pi.single a 1 + p ^ c • Pi.single b 1
  have hL : L a = 1 := by simp [L, hab]
  have fr : AuxNs564 (Matrix.of fun (_ : Unit) β => (L β : AuxNs265 p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    have := congrFun h a
    simp [hL] at this
  have sc : aux_sym_4969 b u (Matrix.of fun (_ : Unit) β => (L β : AuxNs265 p)) = w := by
    ext v l
    rcases v with ⟨⟩
    by_cases lb : l = b
    · subst lb
      simp [aux_sym_4969, L, hb, Pi.single_apply, hab.symm, mul_comm]
    by_cases la : l = a
    · subst la
      simp [aux_sym_4969, L, ha, lb]
    · simp [aux_sym_4969, L, h0 l la lb, la, lb]
  have h := hN.2 (Matrix.of fun (_ : Unit) β => (L β : AuxNs265 p)) d u fr
  rw [sc] at h
  rw [← matrix_zmod_of_nnreal_lem_3 F aux_sym_5944 L hL d]
  exact h

end Rule

theorem aux_eq_lem_11285 (lim : AuxNs3848) {M : aux_sym_3844.{0} (aux_sym_7932 p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : eventuallyFilterDef_6 p x y) (hx' : eventuallyFilterDef_6 p x' y')
    (aux_sym_3679 : ∃ C : ℝ, ∀ᶠ D in atTop, aux_sym_7087 (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := aux_sym_3679
  obtain ⟨c', hc'⟩ := hx'
  have hy' : eventuallyFilterDef_6 p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

theorem aux_lem_29076 {A : Type} [Fintype A] [DecidableEq A] {Z : A → aux_sym_1797 → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω)
    (a : A) : AuxNs2909 fun ω (_ : Unit) => Z a ω := by
  have h := of_zmod_lem_203 aux_sym_5944 (Pi.single a 1) (a := a) (by simp)
  convert h using 3 with ω u
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

section Dense
variable [NeZero p] {D : AuxNs413 W} (S : aux_sym_10109 D) (U : Set ℝ) [W.IsDense]

theorem of_zmod_lem_176 (hγ : aux_sym_8188 p (aux_sym_9676 U)) {m o : ℕ} (ho : o < m + 1) {L : aux_sym_1797 → ZMod (p ^ (m + 1))}
    (hL : AuxNs2909 fun ω (_ : Unit) => L ω) :
    S.aux_sym_113 (aux_sym_9676 U) (o + 1) (fun _ : Unit => fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (L ω)) (Pi.single ((), Fin.last o) 1) =
      S.aux_sym_113 (aux_sym_9676 U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : AuxNs2909 fun ω (_ : Unit) => aux_sym_1256.aux_sym_27 p (o + 1) (L ω) :=
    of_zmod_lem_24 hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.aux_lem_3686 hγ hL', S.aux_lem_3686 hγ hL, Fin.val_last]
  rw [← S.aux_eq_lem_2411 (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end AuxNs2131

end aux_sym_5167.aux_sym_10058
