import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone.MvpolyAlgHomNs7
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {n : ℕ}

private abbrev auxDef_4941 (X : aux_sym_6047 n) : AuxNs1828 := ⟨X.K, Fin n, X.τ, X.basis.1⟩

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P := (aux_lem_31905 σ σ g g' P P).1 h hP

private theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  have := (aux_lem_31905 σ σ g g 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using this

private theorem mvpoly_lem_226 {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 1 1 (X i) (X i)).2.2.1 i

private theorem mvpoly_lem_83 {σ : Type} (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.1

private theorem aux_lem_8754 {σ : Type} {g g' : ℕ} {P R : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hR : aux_sym_388 g' R) : aux_sym_388 (g + g') (P * R) :=
  (aux_lem_31905 σ σ g g' P R).2.2.2.2.2.2.1 hP hR

private theorem aux_lem_9332 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (k : ℕ) :
    aux_sym_388 (k * g) (P ^ k) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem mvpoly_lem_247 {σ : Type} (i : σ) (k : ℕ) : aux_sym_388 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using aux_lem_9332 (mvpoly_lem_226 i) k

private theorem aeval_of_mvpoly_lem_47 {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, aux_sym_388 g' (f i)) : aux_sym_388 (g + g * g') (aeval f P) :=
  (aux_lem_31905 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem aux_sym_10705 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hB, hz⟩

private theorem aeval_of_mvpoly_lem_77 {G : ℕ → ℕ} (h_step_15592 : AuxNs32.AuxNs263 G) {X : aux_sym_6047 n} {ι : Type} {g : ℕ}
    (w : ι → X.K) (hw : ∀ l, aux_sym_9536 g X.τ (w l)) {P : MvPolynomial ι ℤ} (hP : aux_sym_388 g P) :
    aux_sym_9536 (G g) X.τ (aeval w P) :=
  (h_step_15592.2.1 (auxDef_4941 X) g ι).1 w (aeval w P) hw ⟨P, 1, hP, aux_sym_413 g, by simp, by rw [map_one]; exact one_mul (aeval w P : X.K)⟩

private theorem aux_lem_26811 {G : ℕ → ℕ} (h_step_15592 : AuxNs32.AuxNs263 G) {X : aux_sym_6047 n} {g : ℕ} {a : X.K}
    (ha : aux_sym_9536 g X.τ a) : aux_sym_9536 (G g) X.τ a⁻¹ :=
  (h_step_15592.1 (auxDef_4941 X) g a a ha ha).2.2.2.1

private theorem aux_lem_486 (Q : System) {K : Type} [Field K] (x : Fin Q.N → K) (p : Fin Q.N) :
    Q.pow x p = aeval x (if 0 < Q.wt p then (X p ^ (Q.W / (Q.wt p).toNat) : MvPolynomial (Fin Q.N) ℤ) else 0) := by
  unfold System.pow; split_ifs <;> simp

theorem aux_lem_31385 {G : ℕ → ℕ} (h_step_15592 : AuxNs32.AuxNs263 G) {Q : System} {X : aux_sym_6047 n}
    {x : Fin Q.N → X.K} {s : ℕ} (hW : Q.W ≤ s) (hx : ∀ p, aux_sym_9536 s X.τ (x p)) (p : Fin Q.N) :
    aux_sym_9536 (G s) X.τ (Q.pow x p) := by
  rw [aux_lem_486]
  refine aeval_of_mvpoly_lem_77 h_step_15592 x hx ?_
  split_ifs
  · exact aux_sym_6714 ((Nat.div_le_self _ _).trans hW) (mvpoly_lem_247 p _)
  · exact mvpoly_lem_83 s

theorem aux_lem_9030 {G : ℕ → ℕ} (h_step_15592 : AuxNs32.AuxNs263 G) {Q : System} {X : aux_sym_6047 n}
    {x : Fin Q.N → X.K} {a : X.K} {s : ℕ} (hW : Q.W ≤ s) (hx : ∀ p, aux_sym_9536 s X.τ (x p))
    (ha : aux_sym_9536 s X.τ a) (p : Fin Q.N) (e : ℕ) :
    aux_sym_9536 (G (s + Q.W + e)) X.τ (Q.pow x p * a ^ e) := by
  let w : Option (Fin Q.N) → X.K := fun o => o.elim a x
  have hw : ∀ l, aux_sym_9536 (s + Q.W + e) X.τ (w l) := by
    rintro (_ | q)
    · exact aux_sym_10705 (by omega) ha
    · exact aux_sym_10705 (by omega) (hx q)
  have key : Q.pow x p * a ^ e = aeval w ((if 0 < Q.wt p then
      (MvPolynomial.X (some p) ^ (Q.W / (Q.wt p).toNat) : MvPolynomial (Option (Fin Q.N)) ℤ) else 0) *
      MvPolynomial.X none ^ e) := by
    unfold System.pow; split_ifs <;> simp [w]
  rw [key]
  refine aeval_of_mvpoly_lem_77 h_step_15592 w hw (aux_sym_6714 ?_ (aux_lem_8754 (g := Q.W) ?_ (mvpoly_lem_247 none e)))
  · omega
  · split_ifs
    · exact aux_sym_6714 (Nat.div_le_self _ _) (mvpoly_lem_247 _ _)
    · exact mvpoly_lem_83 _

private theorem aux_le_lem_9256 {Q : System} (hL : Q.AuxNs263) (p : Fin Q.N) : (Q.wt p).natAbs ≤ Q.W := by
  by_cases h : Q.wt p = 0
  · simp [h]
  · have hd := hL.weights.2.1 p h
    exact Nat.le_of_dvd hL.weights.1 (Int.natAbs_dvd_natAbs.2 hd |>.trans (by simp))

private def mvpolyDef_240 (Q : System) (p : Fin Q.N) : MvPolynomial (Fin Q.N ⊕ Bool) ℤ :=
  MvPolynomial.X (Sum.inl p) * if 0 ≤ Q.wt p then MvPolynomial.X (Sum.inr false) ^ (Q.wt p).toNat
    else MvPolynomial.X (Sum.inr true) ^ (-Q.wt p).toNat

private theorem aeval_eq_lem_66 (Q : System) {K : Type} [Field K] (z : Fin Q.N → K) (a : K) (p : Fin Q.N) :
    aeval (Sum.elim z fun b => if b then a else a⁻¹) (mvpolyDef_240 Q p) = Q.aux_sym_226 a⁻¹ z p := by
  unfold mvpolyDef_240 System.aux_sym_226
  split_ifs with h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h
    simp [hk, mul_comm]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -Q.wt p by omega)
    have hw : Q.wt p = -(k : ℤ) := by omega
    simp [hw, mul_comm]

private theorem aux_lem_9816 {Q : System} (hL : Q.AuxNs263) {s : ℕ} (hW : Q.W ≤ s) (p : Fin Q.N) :
    aux_sym_388 (1 + s) (mvpolyDef_240 Q p) := by
  have hp := aux_le_lem_9256 hL p
  unfold mvpolyDef_240
  refine aux_lem_8754 (mvpoly_lem_226 _) ?_
  split_ifs
  · exact aux_sym_6714 (by omega) (mvpoly_lem_247 _ _)
  · exact aux_sym_6714 (by omega) (mvpoly_lem_247 _ _)

theorem aeval_lem_28 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_15592 : AuxNs32.AuxNs263 G) {Q : System} {X : aux_sym_6047 n}
    {z : Fin Q.N → X.K} {a : X.K} {s : ℕ} (hL : Q.AuxNs263) (hQ : Q.AuxNs32 s) (hz : ∀ p, aux_sym_9536 s X.τ (z p))
    (ha : aux_sym_9536 s X.τ a) :
    (∀ p, aux_sym_9536 (G^[4] s) X.τ (Q.aux_sym_226 a⁻¹ z p)) ∧
      ∀ S l, aux_sym_9536 (G^[4] s) X.τ (aeval (Q.aux_sym_226 a⁻¹ z) (Q.δ S l))⁻¹ := by
  have aux_sym_6294 : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) _) (hG.2 b)
  have hsG : s + 2 ≤ G s := aux_sym_6294 s
  have hW : Q.W ≤ s := by have := hQ.1; omega
  let w : Fin Q.N ⊕ Bool → X.K := Sum.elim z fun b => if b then a else a⁻¹
  have hw : ∀ l, aux_sym_9536 (G s) X.τ (w l) := by
    rintro (q | _ | _)
    · exact aux_sym_10705 (by omega) (hz q)
    · exact aux_lem_26811 h_step_15592 ha
    · exact aux_sym_10705 (by omega) ha
  have aux_sym_10764 : ∀ b, b ≤ G b := fun b => by have := aux_sym_6294 b; omega
  have aux_sym_4030 : G^[3] s ≤ G^[4] s := by
    rw [Function.iterate_succ_apply']; exact aux_sym_10764 _
  have h_step_43846 : G^[2] s ≤ G^[4] s := by
    refine le_trans ?_ aux_sym_4030; rw [Function.iterate_succ_apply' G 2]; exact aux_sym_10764 _
  have aux_sym_3318 : ∀ p, aux_sym_9536 (G^[2] s) X.τ (Q.aux_sym_226 a⁻¹ z p) := fun p => by
    rw [← aeval_eq_lem_66]
    exact aeval_of_mvpoly_lem_77 h_step_15592 w hw (aux_sym_6714 (by omega) (aux_lem_9816 hL hW p))
  refine ⟨fun p => aux_sym_10705 h_step_43846 (aux_sym_3318 p), fun S l => ?_⟩
  have hB : aux_sym_388 (s + s * (1 + s)) (aeval (mvpolyDef_240 Q) (Q.δ S l)) :=
    aeval_of_mvpoly_lem_47 ((hQ.2 l).2 S).2 _ (aux_lem_9816 hL hW)
  have hle : s + s * (1 + s) ≤ G s := by
    have h1 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 s
    nlinarith
  have aux_sym_1515 : aeval (Q.aux_sym_226 a⁻¹ z) (Q.δ S l) = aeval w (aeval (mvpolyDef_240 Q) (Q.δ S l)) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rw [show (fun i => aeval w (mvpolyDef_240 Q i)) = Q.aux_sym_226 a⁻¹ z from funext (aeval_eq_lem_66 Q z a)]
  rw [aux_sym_1515]
  exact aux_sym_10705 aux_sym_4030 (aux_lem_26811 h_step_15592 (aeval_of_mvpoly_lem_77 h_step_15592 w hw (aux_sym_6714 hle hB)))

end aux_sym_5167.aux_sym_7962.Cone.MvpolyAlgHomNs7
