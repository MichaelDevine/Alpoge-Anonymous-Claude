import Proofs.WittVector.MeasureWittMatrix5
import Proofs.Matrix.MatrixZmodPrime33
import Proofs.Submodule.SubmoduleZmodPrime4

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

open AuxNs3827 in
theorem aux_lem_15441 : auxDef_9787 := by
  intro lim aux_sym_6674 levels h_step_22198 p _ _ W _ D S U lam m hU hI ok o ho ξ aux_sym_444 ι aux_sym_10208 c t hξ h_step_26704 h_step_23599
      hoff hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine aux_sym_6674 p W D S U lam m hU hI ok o ho ξ aux_sym_444 hξ h_step_26704 _ _ hunif (aux_lem_6330 _) fun k => ?_
    cases k
    · exact ⟨1, by simp [matrixDef_132]⟩
    · refine ⟨0, ?_⟩
      simp only [matrixDef_132, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have aux_sym_8282 : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (aux_sym_7932 p)ˣ := Units.mk0 t ht
  set X := aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)
  set V := zmodDef_166 aux_sym_10208 X 0 with hV
  set V' : Bool → aux_sym_1797 → ZMod (p ^ (o + 1)) := fun b ω => aux_sym_1256.aux_sym_27 p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with aux_sym_7719
  set aux_sym_6643 : Matrix Unit Bool (AuxNs265 p) := matrixDef_132 ((p : AuxNs265 p) ^ c) with hw0
  have h_step_52538 : AuxNs2909 fun ω b => V' b ω := of_zmod_lem_24 hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, h_step_3933, h_step_3918⟩, N', hN', h_step_24539, h_step_29155⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ aux_sym_444 ι aux_sym_10208 hξ h_step_26704 h_step_23599 hoff hunif
  obtain ⟨C, hC⟩ := h_step_22198 p W D S U lam m hU hI ok o ho ι c u aux_sym_10208 N N' aux_sym_8282 h_step_23599 hunif h_step_3933 h_step_3918
      h_step_24539 h_step_29155
  have hint : aux_sym_444 V' aux_sym_6643 e' = ξ V aux_sym_6643 e :=
    aux_sym_6674 p W D S U lam m hU hI ok o ho ξ aux_sym_444 hξ h_step_26704 V aux_sym_6643 hunif (aux_lem_6330 _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, matrixDef_132]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, matrixDef_132]⟩
  have hy : aux_sym_444 V' aux_sym_6643 e' = S.G (aux_sym_9676 U) (o + 1) (o + 1)
      (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have aux_sym_9303 : L false = 1 := rfl
    have aux_sym_10077 : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : AuxNs265 p)) = aux_sym_6643 := by
      ext _ b
      cases b <;> simp [hL, hw0, matrixDef_132]
    have hY := AuxNs2131.of_zmod_lem_203 h_step_52538 L aux_sym_9303
    rw [← aux_sym_10077, AuxNs2131.matrix_zmod_of_nnreal_lem_3 h_step_26704.2 h_step_52538 L aux_sym_9303, aux_sym_7719, S.aux_lem_3686 ok.pf hY,
        Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, zmodDef_166, ite_true, Bool.false_eq_true, ite_false,
        zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [aux_sym_1256.aux_sym_3771 hle, aux_sym_1256.aux_sym_6601 hle, aux_sym_1256.zmod_eq_lem_170 hle (_ ^ c), map_pow,
        map_natCast]
    ring
  have htu : ((u : (aux_sym_7932 p)ˣ) : aux_sym_7932 p) = t := rfl
  have hx : eventuallyFilterDef_6 p (fun D => auxDef_4375 (N.tor p D (auxDef_10369 D u)) • S.G (aux_sym_9676 U) (o + 1) (o + 1)
      (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (matrixDef_132 ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : eventuallyFilterDef_6 p (fun D => auxDef_4375 (N.tor p D (auxDef_10369 D u)) • ξ V aux_sym_6643 e)
        (ξ V (aux_sym_4969 true u aux_sym_6643) e) :=
      hN.2 aux_sym_6643 e u (aux_lem_6330 _)
    have aux_sym_9897 : aux_sym_4969 true u aux_sym_6643 = matrixDef_132 ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [aux_sym_4969, hw0, matrixDef_132, htu, mul_comm]
    rw [aux_sym_9897, ← hint, hy] at h
    exact h
  have hx' : eventuallyFilterDef_6 p (fun D => auxDef_4375 (N'.tor p D (auxDef_10369 D u⁻¹)) • S.G (aux_sym_9676 U)
      (o + 1) (o + 1)
      (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (aux_sym_444 V' (matrixDef_132 ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : eventuallyFilterDef_6 p (fun D => auxDef_4375 (N'.tor p D (auxDef_10369 D u⁻¹)) • aux_sym_444 V' aux_sym_6643 e')
        (aux_sym_444 V' (aux_sym_4969 false u⁻¹ aux_sym_6643) e') :=
      hN'.2 aux_sym_6643 e' u⁻¹ (aux_lem_6330 _)
    have hfr : AuxNs564 (aux_sym_4969 false u⁻¹ aux_sym_6643) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [aux_sym_4969, hw0, matrixDef_132, htu, ht] at this
    have hunit : aux_sym_444 V' (Matrix.of fun α l =>
        WittVector.teichmuller p t * aux_sym_4969 false u⁻¹ aux_sym_6643 α l) e' =
        aux_sym_444 V' (aux_sym_4969 false u⁻¹ aux_sym_6643) e' := h_step_26704.2.unit V' (aux_sym_4969 false u⁻¹ aux_sym_6643) e'
            (fun _ => WittVector.teichmuller p t) h_step_52538 hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have aux_sym_10077 : (Matrix.of fun α l => WittVector.teichmuller p t * aux_sym_4969 false u⁻¹ aux_sym_6643 α l) =
        matrixDef_132 ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [aux_sym_4969, hw0, matrixDef_132, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [aux_sym_4969, hw0, matrixDef_132, mul_comm]
    rw [← hunit, aux_sym_10077, hy] at h
    exact h
  exact AuxNs2131.aux_eq_lem_11285 lim hx' hx ⟨C, hC⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

def AuxNs4893 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n)
      (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ)
    (Z X : aux_sym_1797 → ZMod (p ^ n)) (L : ZMod (p ^ n) → AuxNs5727 W.M), MatrixZmodNnrealStruct ζ ξ κ → MatrixZmodSumStruct ζ ξ →
    AuxNs2909 (fun ω b => zmodDef_166 Z X 0 b ω) → (∀ z, matrixZmodDef_40 ζ ξ (zmodDef_166 Z X z) false (L z)) →
    wittZmodNnrealDef_2 ξ (zmodDef_166 Z X 0) L

def AuxNs2449 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n)
    (V : Bool → aux_sym_1797 → ZMod (p ^ n)) (L : ZMod (p ^ n) → AuxNs5727 W.M), p ≠ 2 → MatrixZmodSumStruct ζ ξ →
    AuxNs2909 (fun ω b => V b ω) → wittZmodNnrealDef_2 ξ V L → wittZmodNnrealDef ξ V L

def AuxNs5653 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (m : ℕ) (ζ : AuxNs5297 W (m + 1))
      (ξ : matrixZmodNnrealDef_2 W (m + 1))
    (V : Bool → aux_sym_1797 → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → AuxNs5727 W.M), MatrixZmodSumStruct ζ ξ →
    AuxNs2909 (fun ω b => V b ω) → wittZmodNnrealDef ξ V L → ∀ (z y : AuxNs265 p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : AuxNs265 p, (WittVector.frobenius)^[D + m] x = z →
        aux_sym_7087 (auxDef_4375 (aux_decl_711 L D x) • ξ V (matrixDef_132 y) a) (ξ V (matrixDef_132 (y + z)) a) (c / (p : ℝ) ^ D)

def auxDef_914 : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : matrixZmodNnrealDef_2 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p))
      (X : AuxNs2134 o Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)))
    (φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ), auxDef_1628 S U lam o ξ →
    (∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) →
    AuxNs2909 (fun ω b => zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0 b ω) ∧
    ∀ z, matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (o + 1)) ξ
        (zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) z) false
      ((X.aux_sym_3472 z).map hφ)

def auxDef_1200 : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : matrixZmodNnrealDef_2 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p))
      (X : AuxNs2134 o Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)))
    (φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ), auxDef_1628 S U lam o ξ →
    (∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) →
    ((X.aux_sym_3472 0).map hφ).up =
      ξ (zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0) (matrixDef_132 0)
          (Pi.single ((), Fin.last o) 1)

def auxDef_11086 : Prop := primeNnrealDef_2 fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ aux_sym_444, auxDef_1628 S U lam o aux_sym_444) → (matrixZmodDef_29 S U lam m fun _ => True) →
      wittEventuallyFilterDef S U lam →
    ∀ ξ, auxDef_1628 S U lam m ξ → wittZmodEventuallyDef (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) ξ (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

theorem aux_lem_8954 (h_step_22198 : AuxNs4893) (aux_sym_1799 : AuxNs2449)
    (product : AuxNs5653) (levels : auxDef_914) (base : auxDef_1200) :
    primeNnrealDef_2 fun S U lam _ => wittEventuallyFilterDef S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.aux_sym_9678; omega
  obtain ⟨aux_sym_4795, aux_sym_5807⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := h_step_22198 p W (o + 1) _ ξ _ (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o))
      (fun y => (X.aux_sym_3472 y).map hφ)
    hξ.2 hξ.1.1 aux_sym_4795 aux_sym_5807
  have aux_sym_3254 := aux_sym_1799 p W (o + 1) _ ξ _ _ odd hξ.1.1 aux_sym_4795 T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 aux_sym_4795 aux_sym_3254 z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem aux_lem_25696 (h_step_22198 : AuxNs4893) (aux_sym_1799 : AuxNs2449)
    (product : AuxNs5653) (levels : auxDef_914) (base : auxDef_1200)
    (aux_sym_6569 : auxDef_11086) :
    auxDef_1396 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact aux_sym_6569 p W Dg S U lam m hU hI ok full agree
    (aux_lem_8954 h_step_22198 aux_sym_1799 product levels base p W Dg S U lam m hU hI ok) ξ hξ

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs4893

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def matrixDef_178 (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem zmod_sum_eq_lem (Z X : aux_sym_1797 → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    zmodDef_166 Z X z = fun α ω => ∑ β, ((matrixDef_178 (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * zmodDef_166 Z
        X 0 β ω := by
  funext α ω
  cases α <;> simp [zmodDef_166, matrixDef_178]
  ring

omit [Fact p.Prime] in
theorem aux_lem_24697 {Z X : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 fun ω b => zmodDef_166 Z X 0 b ω)
    (z : ZMod (p ^ n)) :
    AuxNs2909 fun ω b => zmodDef_166 Z X z b ω :=
  h.aux_lem_15845 fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, zmodDef_166, zero_mul, add_zero, Bool.false_eq_true,
        ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem of_matrix_coeff_lem {w : Matrix Unit Bool (AuxNs265 p)} (h : (w () false).coeff 0 ≠ 0) :
    AuxNs564 w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem aux_lem_6330 (y : AuxNs265 p) : AuxNs564 (matrixDef_132 y) :=
  of_matrix_coeff_lem (by simp [matrixDef_132])

omit [NeZero p] in
theorem aux_eq_lem_2424 (r : ℤ) (s : AuxNs265 p) :
    matrixDef_132 s * (matrixDef_178 r).map (Int.cast : ℤ → AuxNs265 p) = matrixDef_132 ((r : AuxNs265 p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, matrixDef_132, matrixDef_178]
  ring

end AuxNs4893

open AuxNs4893 in
theorem aux_lem_19331 : AuxNs4893 := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have h_step_28804 := aux_lem_24697 hU z
  have pull : ∀ s, ξ (zmodDef_166 Z X z) (matrixDef_132 s) a =
      ξ (zmodDef_166 Z X 0) (matrixDef_132 ((z.val : AuxNs265 p) + s)) a := by
    intro s
    have e := hF.pull (zmodDef_166 Z X 0) (matrixDef_178 (z.val : ℤ)) (matrixDef_132 s) a hU
      (by rw [zmod_sum_eq_lem Z X z] at h_step_28804; exact h_step_28804) (aux_lem_6330 s)
    rw [← zmod_sum_eq_lem, aux_eq_lem_2424] at e
    simpa using e
  have hframe : AuxNs564 (aux_sym_4969 false t (matrixDef_132 (y - (z.val : AuxNs265 p)))) :=
    of_matrix_coeff_lem (by simp [aux_sym_4969, matrixDef_132])
  have e1 : ξ (zmodDef_166 Z X 0) (matrixDef_132 y) a =
      ξ (zmodDef_166 Z X z) (matrixDef_132 (y - (z.val : AuxNs265 p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (zmodDef_166 Z X 0) (matrixDef_132 ((z.val : AuxNs265 p) + WittVector.teichmuller p
      ((t⁻¹ : (aux_sym_7932 p)ˣ) : aux_sym_7932 p) *
      (y - (z.val : AuxNs265 p)))) a = ξ (zmodDef_166 Z X z)
          (aux_sym_4969 false t (matrixDef_132 (y - (z.val : AuxNs265 p)))) a := by
    rw [← pull, ← hF.unit (zmodDef_166 Z X z) _ a
        (fun _ => WittVector.teichmuller p ((t⁻¹ : (aux_sym_7932 p)ˣ) : aux_sym_7932 p)) h_step_28804 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [aux_sym_4969, matrixDef_132, ← mul_assoc, ← map_mul]
    · simp [aux_sym_4969, matrixDef_132]
  have h := (hL z).2 _ a t (aux_lem_6330 (y - (z.val : AuxNs265 p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 zmodPrimeDef_17)

namespace AuxNs2449

theorem aux_lem_10313 {p : ℕ} {L : Type} [aux_sym_7861 L] {e f : ℕ → AuxNs723 L} {x : ℕ → aux_sym_6440 L}
    {y z : aux_sym_6440 L}
    (h : eventuallyFilterDef_6 p (fun D => e D • x D) y) (h' : eventuallyFilterDef_6 p (fun D => f D • y) z) :
    eventuallyFilterDef_6 p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem witt_eq_lem_19 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : aux_sym_7932 p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : aux_sym_7932 p) * WittVector.teichmuller p (-1 : aux_sym_7932 p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : AuxNs265 p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : aux_sym_7932 p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (aux_sym_7932 p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem aux_eq_lem_626 (D : ℕ) : auxDef_10369 D (-1 : (aux_sym_7932 p)ˣ) = -1 :=
  Units.ext (by simp [auxDef_10369])

variable {W : zmodPrimeDef_17 p} {n : ℕ}

theorem of_zmod_lem_95 (L : ZMod (p ^ n) → AuxNs5727 W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (aux_sym_7932 p)ˣ) :
    auxDef_4375 (zmodDef_163 L D w (auxDef_13542 D (u : aux_sym_7932 p))) =
      auxDef_4375 ((L 0).tor p D (auxDef_10369 D u⁻¹)) * auxDef_4375 ((L (w * 2⁻¹)).tor p D (auxDef_10369 D (-1))) *
        auxDef_4375 ((L 0).tor p D (auxDef_10369 D (-1))) * auxDef_4375 ((L 0).tor p D (auxDef_10369 D u)) := by
  have h : auxDef_13542 D (u : aux_sym_7932 p) ≠ 0 := (auxDef_10369 D u).ne_zero
  have hu : Units.mk0 (auxDef_13542 D (u : aux_sym_7932 p)) h = auxDef_10369 D u := Units.ext rfl
  have hi : auxDef_10369 D u⁻¹ = (auxDef_10369 D u)⁻¹ := map_inv (Units.map _) u
  unfold zmodDef_163
  simp only [h, ↓reduceDIte]
  rw [hu, aux_sym_6707, hi, aux_eq_lem_626]
  simp only [map_mul, map_inv, mul_assoc]

end AuxNs2449

open AuxNs2449 in
theorem aux_lem_4432 : AuxNs2449 := by
  intro p _ _ W n ζ ξ V L hp h_step_39066 hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : auxDef_13542 D (0 : aux_sym_7932 p) = 0 := map_zero _
    beta_reduce
    simp only [root, eq_of_zmod_lem_83, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul,
        add_zero]
    exact aux_sym_7087.aux_sym_169 _ le_rfl
  · set u := Units.mk0 t ht
    have step := aux_lem_10313 (aux_lem_10313
        (aux_lem_10313 (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : aux_sym_7932 p) from rfl, of_zmod_lem_95, mul_smul, mul_smul, mul_smul]
    · have hframe : AuxNs564 (matrixDef_132 (y + WittVector.teichmuller p t * (w.val : AuxNs265 p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [matrixDef_132] at h1
      refine h_step_39066.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [matrixDef_132]
      · simp only [matrixDef_132, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero,
            zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one,
              witt_eq_lem_19 hp]
        rw [show (u : aux_sym_7932 p) = t from rfl]
        have h_step_23329 : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : AuxNs265 p) ^ n ∣ (w.val : AuxNs265 p) - 2 * ((w * 2⁻¹).val : AuxNs265 p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (AuxNs265 p))
              ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * h_step_23329

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end
