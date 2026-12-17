import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.General.AuxDefs65
import Proofs.Matrix.MatrixDetLe2
import Proofs.Matrix.MatrixDetIdeal14
import Proofs.Derivation.DerivationMatrixSubmodule4
import Proofs.Matrix.MatrixLocalizationRingHom2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
variable {n l p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : aux_sym_5046 n A} {x y Z Z' : aux_sym_3583 n A} {S T U : Set (Fin l → ℤ)}
def _root_.aux_sym_4729.M.auxDef_13075 {P : ∀ {n l : ℕ}, AuxNs4060 n l → ℕ → aux_sym_5566.AuxStruct24 l → Prop} (k : ℕ) (X : Prop) (_ : X = aux_sym_5566.AuxNs366 P) : Prop :=
  ∀ n l (H : AuxNs4060 n l), aux_sym_5566.Std H → ∃ c ≤ k * ((aux_sym_9261 H.L ℤ).det.natAbs + 6), 0 < c ∧ ∀ Λ, P H c Λ
theorem aux_le_lem_7967 (s : aux_sym_5566.Std H) : ∃ c ≤ 1 * ((aux_sym_9261 H.L ℤ).det.natAbs + 6), 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p →
    (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧ ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → AuxStruct77 H μ A := by
  refine ⟨(aux_sym_9261 H.L ℤ).det.natAbs + 6, by omega, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (aux_sym_9261 H.L A).det = (aux_sym_9261 H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (aux_eq_lem_6327 _))).symm
  exact ⟨d A ▸ u _ (fun z => s.aux_sym_9261 (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
end aux_sym_6671.aux_sym_4504.aux_sym_6424
namespace aux_sym_6671.aux_sym_6522
open Matrix Filter aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
variable {n l m m' m'' p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ Λ' : aux_sym_5566.AuxStruct24 l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : AuxStruct76 n m R} {b : AuxStruct76 n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : aux_sym_5046 n A} {u : Fin m → A}
theorem aux_lem_22010 : aux_sym_4729.M.auxDef_13075 1 aux_sym_1345 rfl := fun _ _ H s => (aux_le_lem_7967 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h aux_sym_5355 => by
  have o := aux_sym_3139 ok
  refine ⟨o.aux_exists_lem_380 hp h aux_sym_5355, fun Y t => ?_⟩
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := o.aux_lem_20795 hp h aux_sym_5355 t
  have := h.2.2.1
  exact ⟨aux_sym_8407, fun i j => Ideal.mem_span_singleton.2 (aux_sym_6691 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).aux_sym_10918 h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) aux_sym_8407 (low (e ▸ aux_sym_6691)), fun _ _ => o.aux_lem_31803 hp h aux_sym_5355 t⟩⟩
theorem aux_lem_2747 : aux_sym_4729.M.auxDef_13075 1 auxDef_9725 rfl := fun _ _ _ _ => ⟨1, by omega, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ h_step_33489 fl _ _ _ _ _ _ h aux_sym_5355 t =>
  (aux_sym_3139 ok).eq_of_ring_hom_lem_372 hp h aux_sym_5355 t (aux_sym_3139 h_step_33489) fl⟩
theorem aux_lem_4331 : aux_sym_4729.M.auxDef_13075 1 aux_sym_10213 rfl := fun _ _ H s => (aux_le_lem_7967 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa aux_sym_4565 => by
  have o := aux_sym_3139 ok
  have h := of_prime_lem_49 hp (by have := (g.2 p μ hp l w).1; omega) pa
  have aux_sym_5355 := fun x : R →+* A => of_ring_hom_lem_98 (x := x) aux_sym_4565 ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.aux_exists_lem_380 hp h (aux_sym_5355 x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := o.aux_lem_20795 hp h (aux_sym_5355 x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).aux_sym_10918 h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) aux_sym_8407 (low aux_sym_6691)
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := ok.wn
  refine ⟨⟨_, aux_lem_31527 c1 (of_ring_hom_lem_48 aux_sym_5336 x), by rw [aux_sym_5555, Matrix.map_mul, eq_of_ring_hom_lem_222, ← mul_assoc, c2, mul_assoc]⟩, fun d => aux_lem_4758
    (o.aux_lem_31348 h.2.2.2.1 (aux_lem_8855 ok) d) (o.aux_lem_20093 hp h (aux_sym_5355 x) t (d.map_natCast p) (ideal_mem_lem_28 d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have aux_sym_1112 : AuxNs462 _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.aux_exists_lem_380 hp h aux_sym_1112
  have z' := of_ideal_ring_hom_lem_14 φ (aux_le_lem φ) z
  have t₃ := o.aux_lem_31803 hp h aux_sym_1112 t₂ (aux_sym_5355 x') t₁
  rw [AuxNs4985, mul_assoc, ← o.eq_of_ring_hom_lem_372 hp h z.1 z o (aux_lem_8855 ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.aux_exists_lem_380 hp h t₃.1).unique t₃ (o.aux_lem_31803 hp h (aux_sym_5355 x) t z'.1 z')]⟩
theorem aux_lem_10150 : aux_sym_4729.M.auxDef_13075 1 AuxNs2885 rfl := fun _ _ H s => (aux_le_lem_7967 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.aux_sym_1211.elim fun e he => (aux_sym_3139 ok).aux_lem_18544 hp h G e he x, fun _ => G.exists_of_ideal_lem h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩
end aux_sym_6671.aux_sym_6522
namespace aux_sym_6671.aux_sym_6522
open Matrix Filter aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
variable {n l m p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {t : Fin m → R} {η : R →+* S} {h : R} {M N : aux_sym_5046 n A}
theorem aux_lem_16435 : aux_sym_4729.M.auxDef_13075 1 detIdealLocalRingDef_2 rfl := fun _ _ H s => (aux_le_lem_7967 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R S _ _ a b η o _ r k o' ⟨e, he⟩ r' aux_sym_1524 aux_sym_4494 fl => by
  have := o'.pad.2
  have := Fact.mk hp
  have G := (g.2 p μ hp l w).2 S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have J : IsUnit (of fun i j => b.d i (η (a.t j))).det := by
    refine isUnit_of_mul_isUnit_left (y := (of fun i j => (k⁻¹ *ᵥ fun c => η (a.A i c)) (e j).1).det) ?_
    rw [← det_mul]
    convert he using 2
    ext i j
    have q : ∀ v, (AuxNs51 H μ S *ᵥ ad H.L S v *ᵥ G.h) (e j).1 = v (e j).1 := fun v => by
      rw [L.aux_eq_lem_10312 _ G.h, G.aux_eq_lem_6403]; simp [AuxNs51, aux_sym_6867, mulVec_diagonal, (e j).2.1]
    have := congrArg (fun M => (AuxNs51 H μ S *ᵥ (k⁻¹ * M) *ᵥ G.h) (e j).1) (fl i)
    simp only [mul_add, nonsing_inv_mul_cancel_left _ _ (det_lem_27 aux_sym_1524), ← mul_assoc k⁻¹ _ k, (aux_lem_28887 aux_sym_1524).1.2,
      nonsing_inv_mul_cancel_right _ _ (det_lem_27 aux_sym_1524), add_mulVec, mulVec_add, G.aux_eq_zero_lem_1702 (aux_sym_3805 (aux_lem_100 aux_sym_4494 (det_lem_27 aux_sym_1524)) (aux_lem_2257 _ aux_sym_4494)),
      zero_add, q] at this
    simpa [o'.dt, mulVec_sum, mulVec_smul, mul_apply, ite_apply] using this.symm
  have e' : aux_sym_9612 p (η ∘ a.t) := o'.aux_sym_4369.aux_sym_7737 o'.dt J
  obtain ⟨-, _, f, aux_sym_7073, aux_sym_8806⟩ := id r
  obtain ⟨-, _, f', h_step_11368, ft'⟩ := id r'
  have := r'.ideal_of_prime_lem hp
  refine ⟨J, fun z d => by_contra fun c => ?_, fun φ => aux_sym_103 hp r' o.aux_sym_4369 e', fun V _ _ x x' _ u v =>
    (aux_sym_8075 h_step_11368 ft').2.2.1.elim fun _ y => e'.aux_decl_367 y u fun i => DFunLike.congr_fun v _⟩
  obtain ⟨Q, q, y⟩ := (aux_sym_8075 aux_sym_7073 aux_sym_8806).2.2.2 z c
  obtain ⟨u, v, y⟩ := Ideal.mem_span_pair.1 y
  refine e'.aux_lem_150 (Ideal.Quotient.mk (.span {(p : S)})) q ?_
  rw [show MvPolynomial.aeval (η ∘ a.t) Q = η (MvPolynomial.aeval a.t Q) from
    ((MvPolynomial.map_aeval _ η Q).trans (MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl)).symm, ← y, map_add, map_mul, map_mul, map_natCast]
  exact dvd_add (d.mul_left _) (dvd_mul_left _ _)⟩
theorem aux_lem_32655 : aux_sym_4729.M.auxDef_13075 1 auxDef_11640 rfl := fun _ _ H s => (aux_le_lem_7967 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ => by
  have o := aux_sym_3139 ok
  have p2 : p ≠ 2 := by have := (g.2 p μ hp l w).1; omega
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := ok.wn
  refine ⟨?_, fun φ x e => ⟨1, e ▸ of_ideal_ring_hom_lem_4, (one_mul _).symm⟩, ?_, fun f => ?_, fun u => ?_⟩
  · rintro m' b η k _ aux_sym_6407 fl ⟨Y₀, t₀, rfl⟩ cm B _ ψ x _ _ pa aux_sym_4565 ⟨Y₁, t₁, rfl⟩ ⟨Y₂, t₂, rfl⟩
    have h := of_prime_lem_49 hp p2 pa
    obtain ⟨Y₃, t₃, -⟩ := o.aux_exists_lem_380 hp h (x := (x.comp b.φ).comp η) (x' := (ψ.comp x).comp η) fun f => t₁.1 (η f)
    have z := of_ideal_ring_hom_lem_14 x (aux_le_lem x) t₀
    rw [AuxNs4985, (o.aux_exists_lem_380 hp h t₂.1).unique t₂ (o.aux_lem_31803 hp h z.1 z t₃.1 t₃), show a.G.map (x.comp η) = (a.G.map η).map x from rfl,
      mul_assoc Y₃, mul_assoc Y₃, ← Matrix.map_mul, ← Matrix.map_mul, cm, Matrix.map_mul, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) ((aux_sym_3139 aux_sym_6407).eq_of_ring_hom_lem_372 hp h t₁.1 t₁ o fl t₃)
  · rintro φ x _ _ f pa aux_sym_4565 ⟨Y, y, rfl⟩ ⟨k', -, rfl⟩ aux_sym_1524 aux_sym_4494 cm
    have a' := of_ring_hom_lem_48 aux_sym_1524 φ
    refine ⟨⟨fun z => by
      simpa only [cm.trans rfl, nonsing_inv_mul_cancel_left _ _ (det_lem_27 a')] using aux_sym_3805 (aux_lem_100 (aux_decl_667 aux_sym_4494 φ) (det_lem_27 a')) (aux_sym_3805 z aux_sym_4494),
      fun z => of_det_lem_7 aux_sym_4494 (det_lem_27 aux_sym_1524).isRegular (cm.symm ▸ aux_sym_3805 (aux_decl_667 aux_sym_4494 φ) z)⟩, ?_⟩
    obtain ⟨u, hu⟩ := aux_lem_19832 w a' (aux_decl_667 aux_sym_4494 φ)
    obtain ⟨v, aux_sym_6589⟩ := aux_lem_19832 w aux_sym_1524 aux_sym_4494
    refine ⟨u⁻¹ * v, u.isUnit.dvd_mul_left.1 ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 ?_)⟩
    have := congrArg (fun M => Ideal.Quotient.mk (.span {(p : A)}) (aux_sym_4504.aux_decl_814 H μ M)) cm
    beta_reduce at this
    rw [aux_eq_lem_11653 w aux_sym_4494, map_mul, eq_of_ring_hom_lem_375, eq_of_ring_hom_lem_375 (M := _ * _), Matrix.map_mul, 
      show Y.map (Ideal.Quotient.mk (.span {(p : A)})) = (1 : aux_sym_5046 _ A).map (Ideal.Quotient.mk _) from
      Matrix.ext fun i j => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((o.aux_lem_20795 hp (of_prime_lem_49 hp p2 pa) y.1 y).2 i j)),
      ← Matrix.map_mul, one_mul, Matrix.map_mul, aux_lem_21163 (N := (aux_sym_2935 p H μ A * k').map (Ideal.Quotient.mk (.span {(p : A)}))) fun i j r _ _ z => mul_eq_zero_of_right _
        ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 (by
          rw [aux_sym_2935, diagonal_mul]; exact (dvd_pow_self _ (by have := abs_le.1 (w r); omega)).mul_right _))] at this
    simp only [← eq_of_ring_hom_lem_375] at this hu
    rw [← hu, ← aux_sym_6589] at this
    rw [mul_sub, Units.val_mul, mul_assoc, u.mul_inv_cancel_left, map_sub, map_mul, map_mul, ← this, mul_comm, sub_self]
  · rw [aux_sym_5555, show aux_sym_4504.aux_decl_814 H μ (aux_sym_2935 p H μ R * k) = aux_sym_4504.aux_decl_814 H μ k from congrArg det (Matrix.ext fun i j => by simp [aux_sym_2935, i.2])]
    exact aux_lem_19832 w aux_sym_5336 fun i j c => (o.pad.1.pow _).1 ((diagonal_mul _ k i j).symm.trans
      ((congrFun₂ aux_sym_5555 i j).symm.trans ((f i j c).trans (mul_zero _).symm)))
  have G := (g.2 p μ hp l w).2 R _ o.pad.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨Z, ⟨aux_sym_7014, aux_sym_619⟩, -⟩ := G.aux_sym_7269 (aux_lem_28887 aux_sym_5336) (G.of_det_lem_9 aux_sym_5336 (by rwa [aux_sym_5555, det_eq_lem_82] at u))
  have y : a.G * (k⁻¹ * ex H Z) = ex H ((p : R) • Z) * aux_sym_2935 p H μ R := by
    rw [aux_sym_5555, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_lem_27 aux_sym_5336), G.aux_eq_lem_1038 aux_sym_7014]
  have d : AuxNs6441 H μ (aux_sym_2935 p H μ R) := fun i j c => diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) c.ne)
  have q : ∀ Y, AuxNs6441 H μ (Y * ex H ((p : R) • Z)) ↔ AuxNs6441 H μ (Y * a.G) := fun Y =>
    ⟨fun z => of_det_lem_7 aux_sym_619 (det_lem_27 (aux_lem_31527 (aux_lem_28887 aux_sym_5336) (G.aux_lem_4144 aux_sym_7014))).isRegular (by rw [mul_assoc, y, ← mul_assoc]; exact aux_sym_3805 z d),
      fun z => of_det_lem_7 d (by rw [aux_sym_2935, det_diagonal, Finset.prod_pow_eq_pow_sum]; exact o.pad.1.pow _)
        (by rw [mul_assoc, ← y, ← mul_assoc]; exact aux_sym_3805 z aux_sym_619)⟩
  obtain ⟨e, he⟩ := ok.aux_sym_1211
  exact (existsUnique_congr fun φ => ⟨fun ⟨b, Y, c, d⟩ => ⟨fun f => by simpa using add_mem (b f) (ok.pad.2 f), _, ⟨Y, c, rfl⟩,
    (q Y).1 d⟩, fun ⟨_, _, ⟨Y, c, e⟩, d⟩ => ⟨c.1, Y, c, (q Y).2 (e ▸ d :)⟩⟩).1 (o.aux_lem_18544 hp (of_prime_lem_49 hp p2 o.pad) G e he a.φ Z aux_sym_7014)⟩
end aux_sym_6671.aux_sym_6522
namespace aux_sym_6671.aux_sym_6522
open Matrix Filter aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
variable {n l m p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {R S : Type} [CommRing R] [CommRing S] {η : R →+* S}
theorem aux_lem_20896 : aux_sym_4729.M.auxDef_13075 2 auxDef_10730 rfl := fun _ _ H s => by
  obtain ⟨c, _, c0, g⟩ := aux_le_lem_7967 s
  obtain ⟨c', _, -, g'⟩ := aux_lem_4331 _ _ H s
  refine ⟨c + c', by omega, by omega, fun Λ p μ hp l w m R S _ _ a b η o aux_sym_1211 r h aux_sym_6407 lc e => ?_⟩
  have o' := aux_sym_3139 aux_sym_6407
  have := o.pad.2
  have := o'.pad.2
  have := Fact.mk hp
  obtain ⟨aux_sym_838, G⟩ := g p μ hp (by omega) w
  replace G := G S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have p2 : p ≠ 2 := by omega
  have T := aux_lem_2384 hp p2 o.pad.1
  have T' := aux_lem_2384 hp p2 o'.pad.1
  obtain ⟨P, -, -, -, -, aux_sym_10648⟩ := aux_lem_23468 p m R a.t hp r
  obtain ⟨r', inj, -⟩ := aux_sym_10648 S η h lc
  have pS := Ideal.mem_span_singleton_self (p : S)
  have hd : ∀ i f, b.d i (η f) = η (a.d i f) := fun i f => (o.aux_decl_49 pS (b.d i) f).trans (by simp [(e _).1, o'.dt])
  have hB : ∀ i, ad H.L S (b.A i) = (ad H.L R (a.A i)).map η := fun i => (congrArg _ (funext (e i).2).symm).trans (aux_eq_lem_10227 η _)
  have hj : ∀ u, o'.aux_decl_458.aux_sym_3864 u = (o.aux_decl_458.aux_sym_3864 u).map η := fun u => by
    induction u with
    | nil => exact (Matrix.map_one _ (map_zero η) (map_one η)).symm
    | cons i u ih =>
      rw [aux_sym_10149.aux_sym_3864, aux_sym_10149.aux_sym_3864, ih, Matrix.map_add _ (map_add η), Matrix.map_mul]
      exact congrArg₂ _ (Matrix.ext fun _ _ => hd _ _) (congrArg _ (hB i))
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_sym_6407.wn
  have aux_sym_3555 : ∀ E, 0 < E → ∀ j, o.aux_decl_458.aux_sym_8252 p j (8 * E + j / E) := fun E aux_sym_5432 j I y u v =>
    (aux_sym_6549 T' o'.aux_decl_458 o'.aux_sym_4369 o'.dt (fun f => Ideal.mem_span_singleton.1 (aux_sym_6407.pad.2 f)) (fun i => o'.aux_decl_49 pS (b.d i))
      (fun i => (aux_sym_6407.flat i).trans (congrArg (· * b.G) (sum_eq_lem_902 _))) (G' := k⁻¹ * aux_sym_2935 p H (-μ) S) (by
        have := G.aux_sym_191.aux_eq_lem_639 (p := p)
        rw [neg_neg] at this
        rw [aux_sym_5555, mul_assoc, ← mul_assoc _ _ k, this, smul_mul_assoc, one_mul, mul_smul_comm, nonsing_inv_mul _ (det_lem_27 aux_sym_5336),
          ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]) E aux_sym_5432 j I y u v).elim fun Q q => aux_decl_209 hp o'.pad.1 lc.2.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => (I i).factorial_ne_zero) (by rw [← q, hj, map_nsmul]; rfl)
  refine ⟨fun E aux_sym_5432 => ⟨8 * E, fun I => ?_⟩, fun a1 a2 φ aux_sym_4565 => ?_⟩
  · choose Q q using aux_sym_3555 E aux_sym_5432 _ I rfl
    exact ⟨of Q, o.aux_sym_2515 _ ▸ Matrix.ext q⟩
  obtain ⟨φ', h_step_53607, cm⟩ := aux_sym_103 hp r' o.aux_sym_4369 r'.aux_sym_4369 aux_sym_4565
  have aux_sym_8320 : ∀ f, φ' (η f) = η (φ f) := DFunLike.congr_fun cm
  obtain ⟨⟨G', h_step_31102, -⟩, f2⟩ := g' Λ p μ hp (by omega) w m S b aux_sym_6407 S φ' (.id S) o'.pad h_step_53607
  obtain ⟨wn, fl, -⟩ := f2 G' h_step_31102
  replace fl : ∀ i, G'.map (b.d i) + G' * ad H.L S (b.A i) =
      ad H.L S (∑ j, b.d i (η (φ (a.t j))) • fun c => η.comp φ (a.A j c)) * G' := fun i => by
    have := fl (b.d i)
    simp only [derivationRingHomSumDef, RingHom.id_apply, o'.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    simpa only [RingHom.comp_apply, RingHom.id_apply, ← aux_sym_8320, (e _).1, (e _).2] using this
  have : IsAddTorsionFree R := ⟨fun k z x y t => (T.aux_sym_6746 k z).1 (by simpa only [nsmul_eq_mul] using t)⟩
  have aux_sym_1860 : ∀ y, aux_sym_9507 η y → AuxNs4571 p η y := fun y ⟨_, q0, q⟩ =>
    of_poly_eval_lem_9 P o'.pad.1 lc.2.2.1 inj ne_zero_of_ideal_lem_7.1 (lc.aux_sym_82 P) lc.2.1 lc.2.2.2 q0 q
  have pd := of_prime_lem_49 hp p2 o'.pad
  obtain ⟨-, _, f, aux_sym_7073, aux_sym_8806⟩ := id r
  obtain ⟨_, _, -, al⟩ := aux_sym_8075 aux_sym_7073 aux_sym_8806
  have aux_sym_9350 : ∀ i j, AuxNs4571 p η (G' i j) := by
    obtain ⟨Y, y, rfl⟩ := h_step_31102
    obtain ⟨v, aux_sym_8407, aux_sym_6691, -⟩ := o.aux_sym_4918 hp pd (x := η.comp φ) (x' := b.φ.comp η) (of_ring_hom_lem_98 aux_sym_6407.pad.2 aux_sym_4565)
    simp only [RingHom.comp_apply, (e _).1] at aux_sym_8407
    rw [((o'.aux_sym_110 hp pd y.1 (u := -v) fun i => show φ' (b.t i) = b.φ (b.t i) + p * -v i by
      rw [aux_sym_8407, ← (e i).1, aux_sym_8320]; ring).2 _).1 y, ← (aux_sym_81 o.aux_decl_458 o'.aux_decl_458 o.dt hd hB _ _ _).2,
      show ((RingHom.id S).comp b.φ).comp η = _ from aux_sym_6691.symm]
    exact of_matrix_ring_hom_lem_8 hp p2 P (aux_decl_298 hp pd) rfl (fun _ _ => aux_iff_lem_462.1) o.aux_decl_458 φ (fun i => AuxNs4571.aux_decl_448 P o'.pad.1 lc.2.2.1 (aux_sym_8407 i ▸ aux_sym_1860 _ (a1 i)))
      fun i j => aux_sym_1860 _ (a2 i j)
  choose G₀ hG using aux_decl_782 hp o'.pad.1 lc.2.2.1 P AuxNs462.T.aux_sym_799 al (lc.aux_sym_82 P) lc.2.1 lc.2.2.2 aux_sym_9350 (aux_decl_814 T T' o.aux_decl_458 o'.aux_decl_458 o.aux_sym_4369 r'.aux_sym_4369 o.dt
    hd hB (fun f => Ideal.mem_span_singleton.1 (aux_sym_4565 f)) (fun i => o.aux_decl_49 (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => (fl i).trans (congrArg (· * G') (sum_eq_lem_902 _))) aux_sym_3555)
  obtain rfl : (of G₀).map η = G' := Matrix.ext hG
  refine ⟨of G₀, φ', ⟨⟨o.pad, aux_sym_4565⟩, o.aux_sym_4369, o.dt, o.sub, o.aux_sym_7285, aux_sym_1211, fun i => Matrix.map_injective inj ?_,
    aux_lem_19953 G o'.pad.1 lc.2.2.1 inj wn⟩, h_step_53607, cm, h_step_31102⟩
  beta_reduce
  rw [Matrix.map_add _ (map_add η), Matrix.map_mul, Matrix.map_mul, ← hB, ← aux_eq_lem_10227]
  refine Eq.trans (congrArg (· + _) (Matrix.ext fun _ _ => (hd _ _).symm)) ((fl i).trans ?_)
  congr 2; ext; simp [hd]
end aux_sym_6671.aux_sym_6522
namespace aux_sym_6671.aux_sym_4504.aux_sym_10933
open Matrix aux_sym_6424 Filter
open aux_sym_7836 (AuxNs4060)
variable {n l m m' p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : AuxStruct76 n m R} {a' : AuxStruct76 n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : aux_sym_5046 n A} {π : A}
theorem aux_lem_16335 : aux_sym_4729.M.auxDef_13075 4 (auxDef_4276 fun p _ _ H μ Λ _ => AuxStruct224 p H μ Λ) rfl := fun n l H s => by
  obtain ⟨c0, _, p0, h0⟩ := aux_le_lem_7967 s
  obtain ⟨c1, _, -, h1⟩ := aux_sym_6522.aux_lem_22010 n l H s
  obtain ⟨c2, _, -, h2⟩ := aux_sym_6522.aux_lem_2747 n l H s
  obtain ⟨aux_sym_10146, _, -, h3⟩ := aux_sym_6522.aux_lem_10150 n l H s
  exact ⟨c0 + c1 + c2 + aux_sym_10146, by omega, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩
end aux_sym_6671.aux_sym_4504.aux_sym_10933
namespace aux_sym_6671.aux_sym_4504.aux_sym_10933
open Matrix aux_sym_6424 IsLocalRing
open aux_sym_7836 (AuxNs4060)
theorem aux_le_lem_7878 {ℱ : ℕ → ℕ} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) {n l R₀ : ℕ} {H : AuxNs4060 n l} (σ : aux_sym_5566.Std H) (B : aux_sym_4729.aux_sym_6058 R₀) (s₀ : aux_sym_4729.aux_sym_5566.Sc R₀ H.L) :
    ∃ c ≤ 2 * ℱ R₀, aux_sym_2949 H c := by
  obtain ⟨c, _, -, h⟩ := aux_sym_4729.aux_sym_5566.aux_le_lem_8572 (σ := σ) (s := s₀) (h := aux_sym_4729.aux_sym_5566.aux_le_lem_8616 B)
  have := aux_sym_4729.aux_sym_5566.aux_le_lem_3396 (k := 3) aux_sym_10862 B
  obtain ⟨c', _, -, h'⟩ := (aux_sym_4729.aux_sym_5566.aux_decl_435 aux_sym_10862).aut n l H σ R₀ B s₀
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have aux_sym_4002 : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → aux_sym_5566.AuxNs149 c' (⊤ : Subring R) := fun u =>
    (aux_sym_4002 u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : aux_sym_5046 n R}, IsUnit ((c + c').factorial : R) → g ∈ aux_sym_5566.G H Λ ⊤ →
      auxDef_3608 H Λ g ∧ g⁻¹ ∈ aux_sym_5566.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.aux_lem_22736 m, fun i j z => by_contra fun k => z (aux_sym_5566.aux_sym_10.aux_mem_lem_1235 m i j k)⟩,
    ((h _ u).1.aux_lem_3476 m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', by omega, fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (det_lem_27 a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((aux_lem_28887 a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (of_ring_hom_lem_48 a τ).1
  rw [aux_sym_5566.aux_sym_8422 (h _ u').1.two] at q'
  rw [aux_sym_5566.aux_sym_8422 t] at q
  obtain ⟨δ, ⟨d1, k, aux_sym_5336, aux_sym_5555⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', aux_sym_3657, aux_sym_9236⟩, -⟩ := (q 1).1 (aux_lem_28096 (Λ := ⊤)).1
  have mp : ∀ {δ : aux_sym_5046 n ℤ} {g k : aux_sym_5046 n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, aux_sym_5566.aux_sym_6413 τ t aux_sym_5336, mp aux_sym_5555⟩ ⟨d2, _, mul_mem (aux_sym_5566.aux_sym_6413 τ t aux_sym_3657) m, by
    rw [← mul_assoc, ← mp aux_sym_9236, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from aux_eq_lem_12856 (aux_sym_4002 u).isRegular (by
    rw [aux_sym_5555, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, aux_sym_9236, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_lem_27 (a1 u aux_sym_3657).1)])]
  exact mul_mem (a1 u aux_sym_3657).2 aux_sym_5336
end aux_sym_6671.aux_sym_4504.aux_sym_10933
namespace aux_sym_6671.AuxNs2628
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K aux_sym_6671.aux_sym_4504.A aux_sym_6671.aux_sym_4504.aux_sym_10933
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_7836 (aux_sym_3395)
variable {D : AuxStruct54} {C : D.AuxNs171} {p d : ℕ} {α β : aux_sym_5046 D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' : aux_sym_3583 D.n ℝ} {u : ℕ → aux_sym_5046 D.n ℤ}
theorem aux_lem_26613 {ℱ : ℕ → ℕ} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) : aux_sym_4729.aux_sym_5566.aux_sym_10849 (fun R => 2 * ℱ R + 1) ringHomDef_184 rfl := fun _ _ H s R₀ B s₀ =>
  (aux_le_lem_7878 aux_sym_10862 s B s₀).elim fun c ⟨b₀, g⟩ => ⟨c + 1, Nat.succ_le_succ b₀, c.succ_pos, fun _ R k k' _ _ _ _ x x' a u h => by
  replace u : IsUnit (c.factorial : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial c.le_succ)) u
  have key : ∀ (k : Type) [Field k] (x : R →+* k), a.map x ∈ aux_sym_5566.G H ⊤ ⊤ ↔ a.map (algebraMap R (FractionRing R)) ∈ aux_sym_5566.G H ⊤ ⊤ :=
    fun k _ x => by
      have := RingHom.ker_isPrime x
      let L := Localization.AtPrime (RingHom.ker x)
      have u' : IsUnit (c.factorial : L) := map_natCast (algebraMap R L) _ ▸ u.map _
      have t : ∀ (k : Type) [Field k] (z : R →+* k), (∀ s : (RingHom.ker x).primeCompl, IsUnit (z s)) →
          (a.map z ∈ aux_sym_5566.G H ⊤ ⊤ ↔ a.map (algebraMap R L) ∈ aux_sym_5566.G H ⊤ ⊤) := fun k _ z i => by
        rw [← IsLocalization.lift_comp (S := L) i]
        exact ⟨g.desc (IsLocalization.lift i) u' (of_ring_hom_lem_48 (Λ := ⊤) ⟨h, fun _ _ _ => trivial⟩ (algebraMap R L)),
          aux_sym_5566.aux_sym_6413 (IsLocalization.lift i) (g.two u')⟩
      exact (t k x fun s => Ne.isUnit s.2).trans (t _ _ fun s => Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
        (ne_zero_of_map (f := x) s.2))).symm
  exact fun m => (key k' x').2 ((key k x).1 m)⟩
end aux_sym_6671.AuxNs2628
