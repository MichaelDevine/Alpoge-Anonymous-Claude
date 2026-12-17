import Proofs.NumberField.NumberFieldMvpolyMatrix120
import Proofs.NumberField.NumberFieldMvpolyMatrix121
import Proofs.Derivation.DerivationMatrixSubmoduleEq6
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_6276
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 Subring aux_sym_1752
section
variable {F : Type} [Field F] {S T Q : Subring F} {a : F} (δ : Derivation ℤ F F)
def AuxStruct23 (Q : Subring F) : Subring F where
  carrier := {a | a ∈ Q ∧ δ a ∈ Q}
  mul_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨mul_mem a c, by rw [δ.leibniz]; exact add_mem (mul_mem a d) (mul_mem c b)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨add_mem a c, by rw [map_add]; exact add_mem b d⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' := fun ⟨a, b⟩ => ⟨neg_mem a, by rw [map_neg]; exact neg_mem b⟩
def aux_sym_10459 : Subfield F where
  carrier := {a | δ a = 0}
  mul_mem' := fun (a : δ _ = 0) (b : δ _ = 0) => by simp [a, b]
  one_mem' := δ.map_one_eq_zero
  add_mem' := fun (a : δ _ = 0) (b : δ _ = 0) => by simp [a, b]
  zero_mem' := map_zero δ
  neg_mem' := fun (a : δ _ = 0) => by simp [a]
  inv_mem' := fun _ (a : δ _ = 0) => (δ.leibniz_inv _).trans (by rw [a, smul_zero])
def derivationRingHomDef_9 (e : F ≃+* F) : Derivation ℤ F F := .mk' (AddMonoidHom.toIntLinearMap (.mk' (fun a => e (δ (e.symm a))) (by simp)))
  fun a b => show e (δ (e.symm _)) = a * e (δ (e.symm b)) + b * e (δ (e.symm a)) by simp
variable {δ}
theorem aux_lem_21968 (h : a ∈ AuxStruct23 δ Q) (i : a⁻¹ ∈ Q) : a⁻¹ ∈ AuxStruct23 δ Q :=
  ⟨i, by rw [δ.leibniz_inv]; exact mul_mem (neg_mem (pow_mem i 2)) h.2⟩
theorem aux_mem_lem_2289 (l : S ≤ T) (e : (inclusion l).Etale) (h : ∀ s ∈ S, δ s ∈ T) (m : a ∈ T) : δ a ∈ T := by
  letI := (inclusion l).toAlgebra
  haveI : Algebra.Etale S T := RingHom.etale_algebraMap.1 e
  haveI : IsScalarTower S T F := .of_algebraMap_eq fun _ => rfl
  let d : Derivation S T (F ⧸ (1 : Submodule T F)) := .mk' ⟨⟨fun a => Submodule.Quotient.mk (δ a),
    fun a b => congrArg Submodule.Quotient.mk (δ.map_add a b)⟩, fun c x => (Submodule.Quotient.eq _).2
      (Submodule.mem_one.2 ⟨x * ⟨_, h c c.2⟩, eq_sub_of_add_eq' (δ.leibniz c x).symm⟩)⟩
    fun a b => congrArg Submodule.Quotient.mk (δ.leibniz a b)
  obtain ⟨b, k⟩ := Submodule.mem_one.1 ((Submodule.Quotient.mk_eq_zero _).1 ((d.liftKaehlerDifferential_comp_D ⟨a, m⟩).symm.trans
    (by rw [Subsingleton.elim (KaehlerDifferential.D S T _) 0, map_zero])))
  exact (show b.1 = δ a from k) ▸ b.2
variable [CharZero F]
theorem aux_mem_lem_1454 (l : S ≤ (aux_sym_10459 δ).toSubring) (i : IsIntegral S a) : a ∈ aux_sym_10459 δ := by
  replace i : IsIntegral (aux_sym_10459 δ) a := aux_lem_3233 l i
  let d : Derivation (aux_sym_10459 δ) F F := .mk' ⟨δ.toLinearMap.toAddHom, fun c x => (δ.leibniz c.1 x).trans (by
    rw [show δ c.1 = 0 from c.2, smul_zero, add_zero]; rfl)⟩ δ.leibniz
  have := d.map_aeval (minpoly (aux_sym_10459 δ) a) a
  rw [minpoly.aeval, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))
theorem aux_le_lem_9667 [Algebra aux_sym_4014 F] {O} : aux_sym_2745 F O ≤ (aux_sym_10459 δ).toSubring := aux_le_lem_7038 fun c _ => aux_mem_lem_1454 le_rfl
  (((algebraicClosure.isAlgebraic ℚ ℂ).1 c).isIntegral.map_of_comp_eq (Rat.castHom (aux_sym_10459 δ)) (algebraMap aux_sym_4014 F) (RingHom.ext_rat _ _))
end
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {a : W.F} {S : Subring W.F} {O : Subring ℂ} {M d : ℕ}
  {α β : aux_sym_5046 D.n ℚ} {j j' : Fin W.n} {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} {b : Fin s.m} {δ : Derivation ℤ W.F W.F}
theorem aux_mem_lem_617 (a : 𝓞 K) : W.κ a ∈ W.aux_sym_5530 S := a.isIntegral.map_of_comp_eq (Int.castRingHom S) W.κ (RingHom.ext_int _ _)
theorem aux_sym_874 : ∀ a ∈ S ⊔ aux_sym_2745 W.F O, W.π α a ∈ W.pS α S ⊔ aux_sym_2745 W.F O :=
  sup_le (c := comap (W.π α : W.F →+* W.F) (W.pS α S ⊔ aux_sym_2745 W.F O))
    (fun a m => (le_sup_left : _ ≤ W.pS α S ⊔ aux_sym_2745 W.F O) (aux_iff_lem_624.2 ⟨a, m, rfl⟩))
    (aux_le_lem_7038 fun c m => (le_sup_right : _ ≤ W.pS α S ⊔ aux_sym_2745 W.F O) (alg_hom_iff_lem_22.2 ⟨c, m, ((W.π α).commutes c).symm⟩))
variable (W j j' α O d) in
abbrev Qq : Subring W.F := W.AuxNs34 (3 * d ^ 2) ⊓ W.aux_sym_5530 (W.S j ⊔ W.pS α (W.S j') ⊔ aux_sym_2745 W.F O)
variable (W j j' α) in
def aux_sym_5531 : aux_sym_5046 s.m W.F := of fun i c => W.π α (W.d j' c ((W.π α).symm ((W.P j).t i)))
variable (A : W.AuxNs5052 H N)
include A
theorem aux_eq_lem_9450 (m : 3 ∣ M) : W.S j ⊔ W.B O M (W.i j) = W.AuxNs34 M ⊓ W.aux_sym_5530 (W.S j ⊔ aux_sym_2745 W.F O) := by
  refine le_antisymm (sup_le (le_inf (A.aux_le_lem_10060 m) (le_sup_left.trans aux_le_lem_7668)) (inf_le_inf_left _ (aux_le_lem_8333 A.aux_le_lem_1309))) fun a u => ?_
  have h1 : W.h (W.i j) j 1 ∈ W.aux_sym_5530 (W.Z O (W.i j)) := aux_lem_80 aux_mem_lem_617 (fun l => aux_le_lem_7668 (aux_mem_lem_1974 l)) _
  have n0 : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have h0 := (A.gen j).2.1
  have g1 := mul_mem (natCast_mem _ N) h1
  have g2 := A.aux_le_lem_10060 m (mul_mem (natCast_mem _ N) (A.aux_mem_lem_1720 (j := j) j))
  obtain ⟨n, k⟩ := aux_le_lem_1582 g1 (sup_le (A.aux_sym_9409.2 ⟨⟨fun a => aux_le_lem_1737 _ (aux_mem_lem_617 a), fun l => aux_le_lem_1737 _ (aux_le_lem_7668 (aux_mem_lem_1974 l))⟩,
    ⟨1, by rwa [pow_one, mul_right_comm, mul_inv_cancel₀ n0, one_mul]⟩, ⟨1, by
      rw [pow_one, mul_inv_cancel_right₀ h0]; exact natCast_mem _ N⟩⟩) ((le_sup_left.trans aux_le_lem_7668).trans (aux_le_lem_1737 _))) u.2
  exact aux_le_lem_1628 (S := W.B O M (W.i j)) ⟨g2, g1⟩ (mul_ne_zero n0 h0) le_sup_right (le_sup_left (a := W.S j) (by
    rw [mul_inv]; exact mul_mem (A.aux_sym_9409.1 le_rfl).2.1 (A.aux_sym_9409.1 le_rfl).2.2)) ⟨n, mul_mem (pow_mem g2 n) u.1, k⟩
theorem aux_sym_8429 (m : a ∈ W.S j) : W.d j b a ∈ W.S j := (A.aux_sym_4369 j).2.2.2.1 b ⟨a, m⟩ ▸ ((W.P j).d b ⟨a, m⟩).2
theorem aux_sym_472 (e : W.aux_sym_9612 O M) (m : a ∈ W.S j ⊔ W.B O M (W.i j)) : W.d j b a ∈ W.S j ⊔ W.B O M (W.i j) :=
  let ⟨l, e, _⟩ := e j
  aux_mem_lem_2289 l e (fun _ k => (sup_le (c := AuxStruct23 (W.d j b) _) (fun _ m => ⟨l (le_sup_left (a := W.S j) m), le_sup_left (a := W.S j) (aux_sym_8429 A m)⟩)
    (fun x m => ⟨l (le_sup_right (a := W.S j) m), (show W.d j b x = 0 from aux_le_lem_9667 m).symm ▸ zero_mem _⟩) k).2) m
theorem aux_sym_8772 (m : a ∈ W.S j ⊔ W.S j') : W.d j b a ∈ W.S j ⊔ W.S j' := aux_mem_lem_2289 le_sup_left
  (aux_lem_30390 _ (A.aux_ne_zero_lem_551 aux_lem_5485 (A.aux_sym_1398 j)) (A.aux_eq_lem_14319 le_rfl j') _) (fun _ k => le_sup_left (a := W.S j) (aux_sym_8429 A k)) m
variable (h : aux_sym_10430 D D d α)
include h
theorem aux_sym_10286 : W.aux_sym_6592 ⊤ d := ⟨A.aux_sym_9957 _ ⟨by have := h.1; positivity, dvd_mul_right _ _⟩, fun α k i l => (A.val d α k i l).1⟩
theorem aux_sym_2672 : W.S j ≤ Qq W O d α j j' ∧ W.pS α (W.S j') ≤ Qq W O d α j j' :=
  ⟨le_inf (A.aux_le_lem_10060 (dvd_mul_right _ _)) ((le_sup_left.trans le_sup_left).trans aux_le_lem_7668),
    le_inf (fun _ ⟨_, m, e⟩ => e ▸ A.aux_mem_lem_1327 h (A.aux_le_lem_10060 dvd_rfl m)) ((le_sup_right.trans le_sup_left).trans aux_le_lem_7668)⟩
section
variable (o : W.aux_sym_6592 O d)
include o
theorem aux_decl_16 (l) : W.ζ 1 l / W.ζ α (W.i j') ∈ W.aux_sym_5530 (W.pS α (W.S j') ⊔ aux_sym_2745 W.F O) := by
  rw [← aux_eq_lem_14076 h, ← (A.aux_sym_7843 _ _ _ _ h (aux_lem_33225 h)).1]
  exact mem_of_ring_hom_lem_18 (W.π α : W.F →+* W.F) (fun x m => aux_le_lem_7668 (aux_sym_874 x (A.aux_le_lem_1309 m))) (o.2 _ (aux_lem_33225 h) _ l)
theorem aux_mem_lem_254 : (W.h (W.i j) j' α)⁻¹ ∈ Qq W O d α j j' := ⟨aux_mem_lem_2270 (A.aux_mem_lem_2622 h), aux_le_lem_8333 (sup_le_sup_right le_sup_right _) (by
  obtain ⟨e, k⟩ := A.aux_eq_lem_914 h (W.i j) j'
  rw [k, mul_inv, ← inv_pow, inv_div, ← map_inv₀]
  exact mul_mem (pow_mem (aux_decl_16 A h o _) e) (aux_le_lem_7668 (le_sup_left (a := W.pS α _) ⟨_, (A.aux_sym_9409.1 le_rfl).2.2, rfl⟩)))⟩
theorem aux_le_lem_1463 : ∃ m, Qq W O d α j j' ≤ aux_sym_7481 (W.S j ⊔ W.B O (3 * d ^ 2) (W.i j)) (W.h (W.i j) j' α) m := by
  have w : ∀ l, W.ζ α l / W.ζ 1 (W.i j) ∈ W.aux_sym_5530 (W.S j ⊔ aux_sym_2745 W.F O) := fun l => aux_le_lem_8333 A.aux_le_lem_1309 (o.2 α h _ l)
  have m : W.h (W.i j) j' α ∈ _ := aux_lem_80 aux_mem_lem_617 w _
  have s1 := (le_sup_left.trans aux_le_lem_7668).trans (aux_le_lem_1737 m)
  rw [aux_eq_lem_9450 A (dvd_mul_right _ _)]
  exact ⟨⟨A.aux_mem_lem_2622 h, m⟩, fun a u => (aux_le_lem_1582 m (sup_le (sup_le s1 (A.aux_le_lem_2897 h (A.aux_sym_1398 j) (fun a => s1 (A.aux_mem_lem_64 a))
    (s1 (A.aux_sym_9409.1 le_rfl).2.1) (fun l => aux_le_lem_1737 _ (w l)) (aux_mem_lem_368 _))) ((le_sup_right.trans aux_le_lem_7668).trans (aux_le_lem_1737 m))) u.2).imp
      fun n k => ⟨mul_mem (pow_mem (A.aux_mem_lem_2622 h) n) u.1, k⟩⟩
theorem aux_mem_lem_2291 (u : a ∈ Qq W O d α j j') : W.d j b a ∈ Qq W O d α j j' := by
  obtain ⟨m, k⟩ := aux_le_lem_1463 A h o (j := j) (j' := j')
  have l : W.S j ⊔ W.B O (3 * d ^ 2) (W.i j) ≤ Qq W O d α j j' := (aux_eq_lem_9450 A (dvd_mul_right _ _)).le.trans
    (inf_le_inf_left _ (aux_le_lem_8333 (sup_le_sup_right le_sup_left _)))
  have l' : _ ≤ AuxStruct23 (W.d j b) _ := fun _ m => ⟨l m, l (aux_sym_472 A o.1 m)⟩
  exact (aux_le_lem_1628 m (A.aux_ne_zero_lem_551 h (A.aux_sym_1398 j)) l' (aux_lem_21968 (l' m) (aux_mem_lem_254 A h o)) (k u)).2
end
theorem aux_le_lem_3131 (l : W.S j ≤ (aux_sym_10459 δ).toSubring) : Qq W ⊤ d α j j' ≤ (aux_sym_10459 δ).toSubring := by
  obtain ⟨m, k⟩ := aux_le_lem_1463 A h (aux_sym_10286 A h) (j := j) (j' := j')
  have l' := (aux_eq_lem_9450 A (dvd_mul_right 3 (d ^ 2))).le.trans fun _ u => aux_mem_lem_1454 (sup_le l (aux_le_lem_9667 (O := ⊤))) u.2
  exact k.trans (aux_le_lem_1628 m (A.aux_ne_zero_lem_551 h (A.aux_sym_1398 j)) l' ((aux_sym_10459 δ).inv_mem (l' m)))
theorem aux_sym_211 : (of fun b i => W.d j i (W.π α ((W.P j').t b))) * aux_sym_5531 W α j j' = 1 := mul_eq_one_comm.1 (Matrix.ext fun c i => by
  obtain ⟨δ, e⟩ : ∃ δ : Derivation ℤ W.F W.F, ∀ a, δ a = W.d j i a - ∑ b, W.d j i (W.π α ((W.P j').t b)) *
      W.π α (W.d j' b ((W.π α).symm a)) := ⟨W.d j i - ∑ b, W.d j i (W.π α ((W.P j').t b)) • derivationRingHomDef_9 (W.d j' b) (W.π α).toRingEquiv,
    fun a => congrArg (_ - ·) (aux_sym_7961.P.aux_sym_4711 _ _ a)⟩
  have k : ∀ l, W.ζ 1 l / W.ζ α (W.i j') ∈ aux_sym_10459 δ := fun l => aux_mem_lem_1454 (sup_le (by
    rintro _ ⟨x, m, rfl⟩
    refine (e _).trans (sub_eq_zero.2 ((((A.hk j j' d α h).1.ext i).2 ⟨x, m⟩).trans (Finset.sum_congr rfl fun b _ =>
      congrArg (_ * W.π α ·) (((A.aux_sym_4369 j').2.2.2.1 b _).trans (congrArg _ ((W.π α).symm_apply_apply x).symm)))))) aux_le_lem_9667)
    (aux_decl_16 A h (aux_sym_10286 A h) l)
  have aux_sym_5336 : ∀ a, W.κ a ∈ (aux_sym_10459 δ).toSubring := fun a => aux_le_lem_9667 (A.mem_of_complex_lem_155 ⊤ a)
  have aux_sym_5555 : ∀ l, W.f (W.i j) l ∈ (aux_sym_10459 δ).toSubring := fun l =>
    (div_div_div_cancel_right₀ (A.aux_ne_zero_lem_500 h (A.aux_sym_1398 j')) _ _ ▸ div_mem (k l) (k (W.i j)) : _ / _ ∈ aux_sym_10459 δ)
  have : δ _ = 0 := A.aux_sym_9409.2 ⟨⟨aux_sym_5336, aux_sym_5555⟩, (aux_sym_10459 δ).inv_mem (natCast_mem _ N), (aux_sym_10459 δ).inv_mem (aux_lem_80 aux_sym_5336 aux_sym_5555 _)⟩ ((W.P j).t c).2
  rw [e, sub_eq_zero, ← (A.aux_sym_4369 j).2.2.2.1, ((A.aux_sym_4369 j).2.1.dt i c).1] at this
  rw [Matrix.mul_apply, one_apply, Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  exact this.symm.trans ((em (i = c)).elim (fun z => by simp [z]) fun z => by simp [z, show ¬c = i from Ne.symm z]))
variable (int : aux_sym_7961.AuxNs2474)
include int
theorem aux_sym_3826 (l : W.S j ≤ S) (l' : W.pS α (W.S j') ≤ S) (t : ∀ b, ∀ a ∈ S, W.d j b a ∈ S) (J : ∀ a b, aux_sym_5531 W α j j' a b ∈ S) (a b) :
    (W.c j j' α)⁻¹ a b ∈ S ∧ W.c j j' α a b ∈ S := ((int _ _ _ _ _ _ _ _ _ _ _ _ (A.aux_sym_4369 j).2.1 (A.aux_sym_4369 j').2.1 (A.hk j j' d α h).1
  (aux_sym_211 A h)).2 S (fun _ ⟨x, e⟩ => e ▸ l x.2) (fun _ ⟨x, e⟩ => l' ⟨x, x.2, e⟩) t J a b).symm
theorem aux_mem_lem_49 (o : W.aux_sym_6592 O d) : ∀ a b, (W.c j j' α)⁻¹ a b ∈ Qq W O d α j j' ∧ W.c j j' α a b ∈ Qq W O d α j j' :=
  aux_sym_3826 A h int (aux_sym_2672 A h).1 (aux_sym_2672 A h).2 (fun _ _ => aux_mem_lem_2291 A h o) fun a b => ⟨aux_iff_lem_75.2 fun γ m => by
    have := congrArg (·.map (W.π (aux_sym_3395 γ.1))) (aux_sym_211 A h (j := j) (j' := j'))
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    rw [show (of fun b i => W.d j i (W.π α ((W.P j').t b))).map (W.π (aux_sym_3395 γ.1)) = of fun b i => W.d j i (W.π α ((W.P j').t b)) from
      Matrix.ext fun b i =>
      aux_iff_lem_75.1 (aux_mem_lem_2291 A h o ((aux_sym_2672 A h).2 ⟨_, ((W.P j').t b).2, rfl⟩)).1 γ m] at this
    exact Matrix.ext_iff.2 (left_inv_eq_right_inv (mul_eq_one_comm.1 this) (aux_sym_211 A h)) a b,
  by
    have l : W.pS α (W.S j' ⊔ W.pS α⁻¹ (W.S j)) ≤ W.S j ⊔ W.pS α (W.S j') := map_le_iff_le_comap.2 (sup_le
      (fun x m => (le_sup_right : _ ≤ W.S j ⊔ W.pS α (W.S j')) (aux_iff_lem_624.2 ⟨x, m, rfl⟩)) (by
        rintro _ ⟨x, m, rfl⟩
        exact (le_sup_left : _ ≤ W.S j ⊔ W.pS α (W.S j')) (show W.π α (W.π α⁻¹ x) ∈ W.S j from (A.aux_eq_lem_254 h x).symm ▸ m)))
    exact mem_of_ring_hom_lem_18 (W.π α : W.F →+* W.F) (fun x m => aux_le_lem_7668 (sup_le_sup_right l _ (aux_sym_874 x m))) (aux_mem_lem_2291 A (aux_lem_33225 h) o
      ((aux_sym_2672 A (aux_lem_33225 h)).2 (aux_iff_lem_624.2 ⟨_, ((W.P j).t a).2, (W.π α).eq_symm_apply.2 (A.aux_eq_lem_254 h _)⟩))).2⟩
omit A h

theorem aux_decl_305 : auxDef_9754 := fun D C s K W l H N A j j' => by
  refine ⟨fun b a u => ?_, fun γ m => ?_, fun d α h => ⟨aux_sym_10286 A h, fun O o => ⟨aux_mem_lem_49 A h int o, A.aux_ne_zero_lem_551 h (A.aux_sym_1398 j), aux_mem_lem_254 A h o,
    (aux_sym_2672 A h).2, fun a u => (aux_le_lem_1463 A h o).elim fun m k => (k u).imp fun n k => by
      rw [pow_succ' (W.h _ _ _) n, mul_assoc]; exact mul_mem m k⟩⟩⟩
  · obtain ⟨M, m, k⟩ := A.aux_sym_5190 a
    exact ((aux_eq_lem_9450 A m.2).le (aux_sym_472 A (A.aux_sym_9957 M m) ((aux_eq_lem_9450 A m.2).ge ⟨k, u⟩))).2
  have f : ∀ a ∈ W.S j' ⊔ W.S j, W.π (aux_sym_3395 γ.1) a = a := fun a u => aux_iff_lem_75.1 (sup_le (A.aux_le_lem_10060 dvd_rfl) (A.aux_le_lem_10060 dvd_rfl) u) γ m
  refine aux_sym_3826 A (aux_lem_11085 m) int le_sup_left (fun _ ⟨x, u, e⟩ => le_sup_right (a := W.S j) ((e.symm.trans (A.aux_eq_lem_9244 m u)).symm ▸ u))
    (fun _ _ => aux_sym_8772 A) fun a b => ?_
  have := aux_sym_8772 A (b := b) (le_sup_right (a := W.S j') ((W.P j).t a).2)
  rw [aux_sym_5531, of_apply, (W.π _).symm_apply_eq.2 (A.aux_eq_lem_9244 m ((W.P j).t a).2).symm, f _ this, sup_comm]
  exact this
omit int
theorem aux_lem_32682 (A : W.AuxNs5052 H N) {σ u Ψ} (f : aux_sym_34 K σ) (t : W.AuxStruct247 σ u Ψ) {e e' : W.F →+* W.F} (k : ∀ a, e (W.κ a) = W.κ a)
    (k' : ∀ a, e' (W.κ a) = W.κ a) (q : ∀ l, Ψ (e (W.f (W.i j) l)) = e' (W.f (W.i j) l)) : ∀ a ∈ W.S j, Ψ (e a) = e' a := by
  have aux_sym_5336 : ∀ a, W.κ a ∈ ((Ψ.toRingHom.comp e).eqLocusField e').toSubring := fun a => by
    obtain ⟨c, p, -, r⟩ := A.aux_sym_10288 a
    show Ψ (e _) = _
    rw [k, k', r]
    exact t.cs c c (p ▸ (f _ (a : K).2).symm)
  exact A.aux_sym_9409.2 ⟨⟨aux_sym_5336, q⟩, Subfield.inv_mem _ (natCast_mem _ N), Subfield.inv_mem _ (aux_lem_80 aux_sym_5336 q _)⟩
theorem aux_sym_3034 (A : W.AuxNs5052 H N) {σ u Ψ y y' z} (t : W.AuxStruct247 σ u Ψ) (m : C.AuxNs1714 σ y y' u) (e : W.aux_sym_9184 y a z) : W.aux_sym_9184 y' (Ψ a) (σ z) :=
  let ⟨M, k, v⟩ := A.aux_sym_5190 a; (t.lv M k a).2 v y y' u z m aux_sym_6933 e
theorem aux_le_lem_230 (A : W.AuxNs5052 H N) {σ u y y'} (f : aux_sym_34 K σ) (m : C.AuxNs1714 σ y y' u) (l : W.S j ≤ W.L y) : W.S j ≤ W.L y' := fun a k => by
  obtain ⟨Ψ, t⟩ := A.act σ y y' u f m
  have := (aux_sym_3034 (a := a) A t m (aux_lem_15961 (C.wf _ _ _ _ m).1 ⟨a, l k⟩)).aux_sym_208
  rwa [show Ψ a = a from aux_lem_32682 A f t (e := .id _) (e' := .id _) (fun _ => rfl) (fun _ => rfl) (t.fx _) a k] at this
theorem eq_of_complex_lem_533 (A : W.AuxNs5052 H N) {y} (m : y ∈ D.X) (l : W.S j ≤ W.L y) {g g' : aux_sym_5046 s.N ℂ} (e : g * W.E j y = g' * W.E j y) : g = g' := by
  obtain ⟨⟨k, a⟩, b, -⟩ := A.fr j y _ (aux_sym_9066 m l)
  have : LinearMap.range (W.E j y).mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (((rank_mul_eq_right_of_isUnit_det k _
    ((isUnit_iff_isUnit_det k).1 a.1.1)).symm.trans (b k a).1.1).trans (Module.finrank_fin_fun ℂ).symm)
  refine mulVec_injective (funext fun v => ?_)
  obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.1 this v
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, e]
theorem aux_sym_868 (int : aux_sym_7961.AuxNs2474) (aux_sym_8472 : auxDef_5913) : complexDef_492 := fun D C s K W l H N A j j' σ d α β y y' u u' f h m m' aux_sym_3262 => by
  obtain ⟨β', h', k, -⟩ := (aux_sym_8472 D C σ d α y y' u h m).1 _ _ m'
  obtain rfl := ((aux_sym_8472 D C σ d α y y' u h m).2.1 _ _ _ _ m' aux_sym_3262).1 _ k
  obtain ⟨Ψ, t⟩ := A.act σ y y' u f m
  have z := t.hk d α β' _ _ _ h h' m' aux_sym_3262
  have s1 : ∀ a ∈ W.S j, Ψ a = a := aux_lem_32682 A f t (e := .id _) (e' := .id _) (fun _ => rfl) (fun _ => rfl) (t.fx _)
  have s2 : ∀ a ∈ W.S j', Ψ (W.π α a) = W.π β' a := aux_lem_32682 A f t (e := W.π α) (e' := W.π β') A.aux_eq_lem_10789 A.aux_eq_lem_10789 fun l => by
    show Ψ (W.π α _) = W.π β' _
    rw [A.aux_eq_lem_4550 h, A.aux_eq_lem_4550 h', ← div_div_div_cancel_right₀ (A.aux_sym_1398 j), map_div₀, z, z, div_div_div_cancel_right₀ (A.aux_sym_1398 j)]
  have aux_sym_7098 : ∀ b, ∀ a ∈ Qq W ⊤ d α j j', Ψ (W.d j b a) = W.d j b (Ψ a) := fun b a v => Ψ.eq_symm_apply.1 (sub_eq_zero.1
    (aux_le_lem_3131 A h (δ := W.d j b - derivationRingHomDef_9 (W.d j b) Ψ.symm) (fun x k => sub_eq_zero.2 (Ψ.eq_symm_apply.2
      ((s1 _ (aux_sym_8429 A k)).trans (congrArg _ (s1 x k).symm)))) v))
  have c : (W.c j j' α).map Ψ.toRingHom = W.c j j' β' := by
    have r := (A.hk j j' d α h).1
    have r' := (A.hk j j' d β' h').1
    have e1 : Ψ.toRingHom.comp (W.S j).subtype = (W.S j).subtype := RingHom.ext fun a => s1 _ a.2
    have e2 : Ψ.toRingHom.comp ((W.π α : W.F →+* W.F).comp (W.S j').subtype) = (W.π β' : W.F →+* W.F).comp (W.S j').subtype :=
      RingHom.ext fun a => s2 _ a.2
    have aux_sym_7858 : ∀ i a, Ψ.toRingHom (W.d j i ((W.π α : W.F →+* W.F).comp (W.S j').subtype a)) =
        W.d j i ((W.π β' : W.F →+* W.F).comp (W.S j').subtype a) := fun i a =>
      (aux_sym_7098 i _ ((aux_sym_2672 A h).2 ⟨_, a.2, rfl⟩)).trans (congrArg _ (s2 _ a.2))
    have aux_sym_755 : ∀ i, ((W.c j j' α).map (W.d j i)).map Ψ.toRingHom = ((W.c j j' α).map Ψ.toRingHom).map (W.d j i) := fun i =>
      Matrix.ext fun a b => aux_sym_7098 i _ (aux_mem_lem_49 A h int (aux_sym_10286 A h) a b).2
    refine (int _ _ _ _ _ _ _ _ _ _ _ _ (A.aux_sym_4369 j).2.1 (A.aux_sym_4369 j').2.1 r' (aux_sym_211 A h')).1 _ ?_
    generalize (W.π α : W.F →+* W.F).comp (W.S j').subtype = φ at *
    generalize (W.π β' : W.F →+* W.F).comp (W.S j').subtype = φ' at *
    generalize (W.S j).subtype = φ₀ at *
    generalize Ψ.toRingHom = ψ at *
    have m1 : ∀ {p q : Type} (X : Matrix p q _), (X.map φ₀).map ψ = X.map φ₀ := fun X => congrArg (X.map ·) (congrArg DFunLike.coe e1)
    have aux_sym_1112 : ∀ {p q : Type} (X : Matrix p q _), (X.map φ).map ψ = X.map φ' := fun X => congrArg (X.map ·) (congrArg DFunLike.coe e2)
    refine ⟨r'.ext, ⟨r.lie.1.map ψ.mapMatrix, ?_⟩, ?_, fun i => ?_, ?_⟩
    · have := aux_sym_7961.P.eq_of_matrix_ring_hom_lem_18 r.lie.2 ψ
      simp only [m1, aux_sym_1112] at this
      exact this
    · have := congrArg (ψ ∘ ·) r.aux_sym_4638
      simp only [aux_sym_7961.aux_sym_6279.ad, aux_sym_7961.P.aux_eq_lem_2050, aux_sym_7961.P.eq_of_ring_hom_lem_58, aux_sym_1112, map_comp_sub, ← Function.comp_assoc, ← RingHom.coe_comp, e1, e2] at this
      exact this
    · have := congrArg ψ.mapMatrix (r.flat i)
      rw [map_add, map_mul, map_mul, aux_sym_7961.aux_sym_6279.aux_sym_281, map_sum] at this
      simp only [RingHom.mapMatrix_apply, aux_sym_755, m1, Matrix.map_smul' _ _ _ ψ.map_mul, aux_sym_1112, aux_sym_7858] at this
      exact this
    · have := congrArg (·.map ψ) r.jac
      simp only [Matrix.map_mul, m1, aux_sym_1112] at this
      exact this.trans (congrArg (· * _) (Matrix.ext fun b i => aux_sym_7858 i _))
  have c1 : ∀ a b z, W.aux_sym_9184 y (W.c j j' α a b) z → W.aux_sym_9184 y' (W.c j j' β' a b) (σ z) := fun a b z e => c ▸ aux_sym_3034 A t m e
  refine ⟨h', c1, fun i l w e => z i l ▸ aux_sym_3034 A t m e, fun g g' k l l' e => ?_⟩
  obtain ⟨c₀, p, q⟩ := (A.hk j j' d α h).2 y (C.wf _ _ _ _ m).1 l l'
  obtain ⟨c₁, p', q'⟩ := (A.hk j j' d β' h').2 y' (C.wf _ _ _ _ m).2.1 (aux_le_lem_230 A f m l) (aux_le_lem_230 A f m' l')
  rw [Matrix.mul_assoc, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, ← eq_of_complex_lem_533 A (C.wf _ _ _ _ m).1 l e,
    Matrix.map_mul, show c₁ = c₀.map σ from Matrix.ext fun a b => (p' a b).aux_lem_361 (c1 a b _ (p a b))]
end aux_sym_6671.aux_sym_2206.aux_sym_6276
