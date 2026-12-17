import Proofs.Matrix.MatrixSubmoduleLinearMap57
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective4

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_2295
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157
open aux_sym_6671.aux_sym_3000.Q (aux_iff_lem_1642 aux_sym_6375 aux_mem_lem_972 aux_lem_24486 aux_eq_lem_4433 aux_exists_lem_387 aux_lem_7875)
open aux_sym_6671.LT.A (B complex_eq_lem_416 aux_sym_364 aux_sym_10798 aux_sym_1428)
open aux_sym_6671.AuxNs6498.AuxNs6648 (aux_lem_4604)
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_sym_3395 aux_eq_lem_11509 aux_injective_lem_79 aux_lt_lem_165 aux_sym_8701 auxDef_13783 aux_sym_9260 aux_lem_4726 aux_lem_30736 aux_lem_32960)
open aux_sym_6671.aux_sym_2902.AuxStruct26 (aux_eq_lem_7136)
open aux_sym_6671.AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 finrankDef_2 aux_sym_6058 aux_decl_38 auxDef_501 auxDef_8790 AuxNs4222)
open aux_sym_6671.Top.AuxNs5526 (aux_sym_10497 linear_map_eq_of_matrix_lem_2 matrix_injective_lem_10 aux_eq_lem_14906 aux_eq_lem_6078)

variable {N M p : ℕ} {D D' : AuxStruct54} {C : D.AuxNs171} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {x : T.X}
theorem ring_hom_complex_lt_lem_4 {ζ : ℂ} (h : IsAlgebraic ℚ ζ) :
    aux_sym_1633 fun _ v => ζ ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ, v.V.valuation (σ ζ - ζ) < 1 → σ ζ = ζ := by
  obtain ⟨f, aux_sym_1305, e⟩ := id h
  refine aux_lem_22987 (aux_mem_lem_838 h) (of_prime_lem_76 (aux_lem_13018 fun a : f.rootSet ℂ => aux_mem_lem_838 ((IsAlgebraic.sub ⟨f, Polynomial.mem_rootSet.1 a.2⟩ h).inv))
    fun p v _ k σ l => ((AuxNs462.T.aux_sym_236 v.V).1 l).elim sub_eq_zero.1 fun n => (n (k ⟨σ ζ, Polynomial.mem_rootSet.2 ⟨aux_sym_1305, ?_⟩⟩)).elim)
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom ζ f).trans (by rw [e, map_zero])
theorem aux_sym_8097 (aux_sym_9439 : auxDef_13342) (C : D.AuxNs171) : ∃ (T : aux_sym_6157) (o : AuxNs895 T D) (m : T.aux_sym_6412), Is o 1 C 3 m :=
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  let ⟨T, o, h⟩ := aux_sym_9439 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ =>
    ⟨Q.aux_exists_lem_109 h h (one_mul _) (one_mul _), three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem aux_lem_29301 {k : aux_sym_6424} (r : m.AuxNs243 k x) (f : T.R) : IsAlgebraic k (T.ev x f) :=
  IsIntegral.isAlgebraic (AuxNs462.T.aux_lem_19363 fun O h => m.aux_mem_lem_276 (T.ev x : T.R →+* ℂ) O
    (m.aux_sym_4136 (S := O.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ O))
      (AuxNs462.T.mem_of_alg_hom_lem_6 ((mem_algebraicClosure_iff.1 c.2).tower_top k).isIntegral O h)) fun i => h ⟨_, r i⟩) (m.aux_lem_5776 f))
theorem aux_eq_lem_12475 (h : m.aux_sym_3628 V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  classical
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.aux_sym_9719.1.ne (by simpa using m.aux_sym_9719.2 _ k))
  have le := fun i => (V.valuation_le_one_iff _).2 (h.1 i)
  simp only [aux_sym_6412.aux_sym_176, Finsupp.prod, map_prod, map_pow] at u
  rw [← Finset.mul_prod_erase _ _ r] at u
  exact ⟨i, (pow_eq_one_iff.1 (eq_one_of_one_le_mul_left (pow_le_one' (le i) _)
    (Finset.prod_le_one' fun j _ => pow_le_one' (le j) _) u.ge)).resolve_right (Finsupp.mem_support_iff.1 r)⟩
theorem eq_of_complex_lem_887 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
section
variable (is : Is o 1 C 3 m) (h : m.aux_sym_3628 V x)
include is h
theorem aux_lem_21797 : ∃ x', m.aux_sym_3628 V x' ∧ o.pr x' = o.pr x ∧ ∀ S : Subfield ℂ,
    (∀ i j, C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j ∈ S) → ∀ i, T.ev x' (m.z i) ∈ S := by
  obtain ⟨i, u⟩ := aux_eq_lem_12475 h
  have n : T.ev x (m.z i) ≠ 0 := fun z => by simp [z] at u
  have u' : V.valuation ((Units.mk0 _ n)⁻¹ : ℂˣ).1 = 1 := by simp [u]
  refine ⟨(Units.mk0 _ n)⁻¹ • x, ⟨fun l => (m.aux_sym_7014 l _ x).symm.subst (motive := (· ∈ V))
    (mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u'.le) 1) (h.1 l)), h.2.imp fun c k => ⟨k.1, (congrArg _ (m.aux_lem_1806 c _ x)).trans
      (by rw [map_mul, map_pow, u', one_pow, one_mul, k.2])⟩⟩, eq_of_complex_lem_887 _ _, fun S r l => ?_⟩
  obtain ⟨_, ε, aux_sym_7313, -⟩ := is.aux_sym_7313
  obtain ⟨s, aux_sym_7313⟩ := aux_sym_7313 x
  rw [show T.ev _ (m.z l) = T.ev x (m.z l) / T.ev x (m.z i) from (m.aux_sym_7014 l _ x).trans (by simp [div_eq_inv_mul]), aux_sym_7313, aux_sym_7313,
    mul_div_mul_left _ _ fun z => by simp [aux_sym_7313, z] at u, ← Finset.prod_div_distrib, aux_lem_7875]
  exact prod_mem fun _ _ => r _ _
theorem aux_lem_15327 (S : Subfield ℂ) (r : ∀ i, T.ev x (m.z i) ∈ S) (i j) : C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j ∈ S := by
  obtain ⟨l, u⟩ := aux_eq_lem_12475 h
  obtain ⟨_, ε, aux_sym_7313, -⟩ := is.aux_sym_7313
  obtain ⟨s, aux_sym_7313⟩ := aux_sym_7313 x
  by_cases z : C.θ 3 (o.pr x) j = 0
  · simp [z]
  have := div_mem (r (ε.symm (Fin.cons i fun _ => j))) (r (ε.symm fun _ => j))
  rw [aux_sym_7313, aux_sym_7313, mul_div_mul_left _ _ fun z => by simp [aux_sym_7313, z] at u, aux_lem_7875] at this
  simpa [Fin.prod_univ_succ, pow_succ', mul_div_mul_right _ _ (pow_ne_zero _ z)] using this
end

theorem triv (aux_sym_10256 : F.aux_sym_3740) (aux_sym_1771 : aux_sym_2902.aux_sym_9258) (pc : aux_sym_2902.aux_sym_5976) (sp : aux_sym_2902.auxDef_11408) {α z} (l : Top.aux_sym_10258 D D' α z) : ∃ d, 0 < d ∧
    ∀ (C : D.AuxNs171) (C' : D'.AuxNs171) σ y u u' M, C.AuxNs1714 σ y y u → C'.AuxNs1714 σ (aux_sym_4062 α *ᵥ y + z) (aux_sym_4062 α *ᵥ y + z) u' → 0 < M →
      aux_sym_2711 (M * d) (u' (M * d)) 1 → aux_sym_2711 M (u M) 1 := by
  obtain ⟨⟨U, aux_sym_10120, ce, aux_sym_1530⟩, -⟩ := sp D
  obtain ⟨g, hg⟩ := (α.mulVecLin ∘ₗ U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e =>
    Subtype.ext (Submodule.disjoint_def.1 aux_sym_10120.disjoint _ x.2 ((ce _).2 (l.ker _ e))))
  obtain ⟨d, B, -, d0, hB, -⟩ := aux_lt_lem_165 (LinearMap.toMatrix' (U.subtype ∘ₗ g)) 0
  have q : ∀ a A, aux_sym_7755 a ∈ U → aux_sym_7755 A = α *ᵥ aux_sym_7755 a → B *ᵥ A = (d : ℤ) • a := fun a A u e => aux_injective_lem_79 (by
    rw [aux_eq_lem_11509, hB, smul_mulVec, e, aux_eq_lem_14988, LinearMap.toMatrix'_mulVec]
    exact congrArg _ (congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, u⟩)))
  choose x x1 w aux_sym_3055 e using fun i => Submodule.mem_sup.1 (aux_sym_10120.sup_eq_top.ge (Submodule.mem_top (x := aux_sym_7755 (Pi.single i 1))))
  choose n a A n0 a1 a2 using fun i => aux_sym_2902.aux_lt_lem_566 (x i) (α *ᵥ x i)
  have n1 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => n0 i
  refine ⟨d * ∏ i, n i, mul_pos d0 n1, fun C C' σ y u u' M m m' M0 c => ?_⟩
  have aux_sym_3759 := mul_pos M0 (mul_pos d0 n1)
  refine aux_lem_30736 (aux_sym_6375 m M _ aux_sym_3759 (Dvd.intro _ rfl)) fun i j => ?_
  have aux_sym_8046 : aux_sym_7755 (a j) ∈ U := a1 j ▸ U.smul_mem _ (x1 j)
  have aux_sym_5130 : aux_sym_7755 (A j) = α *ᵥ aux_sym_7755 (a j) := by rw [a1, a2, mulVec_smul]
  obtain ⟨b, A', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_lem_290 aux_sym_10256 aux_sym_1771 (pc D D' C C') (aux_lem_18319 l (aux_sym_1530 y (C.wf _ _ _ _ m).1).1) m m' aux_sym_3759 aux_sym_8046 aux_sym_5130
  have aux_sym_5336 := (((C.wf _ _ _ _ m).2.2.2.2 _ aux_sym_3759 ((n j : ℤ) • Pi.single j 1 - a j)).2 ((ce _).1 (by
    rw [show aux_sym_7755 (_ - a j) = aux_sym_7755 _ - aux_sym_7755 (a j) from funext fun _ => Int.cast_sub _ _, aux_eq_lem_14988, a1, ← e, Int.cast_natCast, ← smul_sub,
      add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (aux_sym_3055 j))) i)
  have aux_sym_5555 : ((M * (d * ∏ i, n i) : ℕ) : ℤ) ∣ (B *ᵥ (A j - A')) i := aux_lem_28156 B (fun s => by
    simpa using dvd_sub (aux_sym_9087 s) (aux_lem_32960 c (A j) s)) i
  rw [mulVec_sub, q _ _ aux_sym_8046 aux_sym_5130, q _ _ aux_sym_8407 aux_sym_6691] at aux_sym_5555
  have aux_sym_3657 := (Int.natCast_dvd_natCast.2 (mul_dvd_mul_left M (mul_dvd_mul_left d (Finset.dvd_prod_of_mem n (Finset.mem_univ j))))).trans
    (dvd_sub ((dvd_add aux_sym_5336 (aux_sym_5404 i)).mul_left d) aux_sym_5555)
  refine Int.dvd_of_mul_dvd_mul_right (a := (d * n j : ℕ)) (Nat.cast_ne_zero.2 (mul_pos d0 (n0 j)).ne') ?_
  convert aux_sym_3657 using 1
  · push_cast; ring
  · simp only [mulVec_sub, mulVec_smul, mulVec_single_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, col_apply,
      one_apply, Pi.single_apply]
    push_cast; ring

theorem aux_lem_6382 : auxDef_3413 := by
  classical
  rintro ⟨-, -, -, -, -, -, -, -, -, -, pc, -, -, sp, -⟩ aux_sym_10256 aux_sym_1771 aux_sym_9439 aux_sym_3437 aux_sym_9828 aux_sym_8806 aux_sym_2110 aux_sym_8675 lm un S al D D' α z c 𝔱 l b
  obtain ⟨d, d0, aux_sym_5955⟩ := triv aux_sym_10256 aux_sym_1771 pc sp l
  obtain ⟨T, o, m, is⟩ := aux_sym_8097 aux_sym_9439 (S.C D')
  obtain ⟨T₁, o₁, m₁, h_step_39053⟩ := aux_sym_8097 aux_sym_9439 (S.C D)
  obtain ⟨T', m', e, L, can, pl, -⟩ := lm D' _ 3 T o m three_pos dvd_rfl is D _ 3 T₁ o₁ m₁ three_pos dvd_rfl h_step_39053 α z l
  have z0 := ((S.C D).base 3 three_pos dvd_rfl).2
  have aux_sym_7014 := ((S.C D').base 3 three_pos dvd_rfl).2
  obtain ⟨N₀, aux_sym_3759, h⟩ := of_prime_lem_76 (R' := fun p v => ∀ M ∈ auxDef_501 D'.n p, AuxNs4222 v (S.C D) M 0) (aux_lem_22987 (aux_lem_22987 (aux_lem_22987 (ring_hom_complex_lt_lem_4 z0) (ring_hom_complex_lt_lem_4 aux_sym_7014))
    (aux_lem_22987 (aux_sym_8675 D' _ 3 T o m three_pos dvd_rfl is).2 (aux_sym_8675 D _ 3 T₁ o₁ m₁ three_pos dvd_rfl h_step_39053).2)) (aux_lem_22987 (aux_lem_22987
      (aux_lem_22987 (aux_lem_24926 (aux_sym_3437 T' m' can)) (aux_lem_24926 (aux_sym_9828 T T' m m' L).1)) (aux_lem_24926 (aux_sym_8806 T' m' (Finset.univ.image₂ (fun a i => L.lam a (m.z i)) .univ))))
        (aux_lem_22987 (un S al D' c 𝔱 b).1 (aux_lem_24926 (aux_mem_lem_972 D'.n d0)))))
    fun p v hp ⟨⟨⟨aux_sym_1305, f1⟩, g, g₁⟩, ⟨⟨G', sl⟩, aux_sym_8806⟩, un, ad⟩ M aux_sym_2996 k σ y u aux_sym_638 aux_sym_8025 aux_sym_6690 mk => by
      refine ⟨?_, fun x r _ i => ⟨_, (aux_sym_4537 v.V).aux_sym_2701 (fun i j => ?_) r i, ((congrArg (· * _) (pow_zero _)).trans (one_mul _)).symm⟩⟩
      swap
      · rw [aux_eq_lem_10887, aux_eq_lem_10765, aux_eq_lem_8533]; exact sub_mem (intCast_mem _ _) (complex_mem_of_subring_lem_3 _ i j)
      obtain ⟨x, rfl⟩ := o₁.im.1.ge ((S.C D).wf _ _ _ _ mk).1
      obtain ⟨t, pt⟩ := (g₁.2.1 x).1 aux_sym_6690
      obtain ⟨x', aux_sym_2431, q, r⟩ := aux_lem_21797 h_step_39053 pt
      rw [eq_of_complex_lem_887] at q r
      obtain ⟨w, rfl⟩ := e.x.surjective x'
      have ev : ∀ i, T'.ev w (m'.z i) = T₁.ev (e.x w) (m₁.z (e.κ i)) := fun i => by rw [e.aux_sym_5355.1, (e.act w).2.2]
      have aux_sym_9569 := ((aux_sym_2110 T₁ T' m₁ m' e v.V p g₁.1 G').1 w).2 aux_sym_2431
      have rk : m'.AuxNs243 k w := fun i => ev i ▸ r k.toSubfield aux_sym_638 _
      have fx := aux_sym_8806 w k σ aux_sym_9569 rk aux_sym_8025 fun i => ev i ▸ r (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) (aux_eq_lem_4433 three_pos dvd_rfl
        (aux_sym_1305.2 σ (aux_sym_8025 _ aux_sym_1305.1 (z0.tower_top k))) mk ((S.C D).wf _ _ _ _ mk).2.2.1) _
      obtain ⟨a, s, s1, s2⟩ := sl.2 w aux_sym_9569
      have aux_sym_3994 : ∀ i, T.ev (s • L.l w) (m.z i) = T'.ev w (L.lam a (m.z i)) := fun i =>
        (m.aux_sym_7014 i s _).trans (by rw [(L.ev.2 a 1 _ (m.aux_sym_7014 i)).2, s1])
      have aux_sym_10818 : o.pr (s • L.l w) = aux_sym_4062 α *ᵥ o₁.pr x + z := by rw [eq_of_complex_lem_887, pl, q]
      obtain ⟨u', mk', -⟩ := aux_exists_lem_387 three_pos dvd_rfl (f1.2 σ (aux_sym_8025 _ f1.1 (aux_sym_7014.tower_top k))) (o.im.1.le ⟨_, rfl⟩)
        (aux_lem_15327 is s2 (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) fun i =>
          aux_sym_3994 i ▸ fx _ (Finset.mem_image₂_of_mem (Finset.mem_univ a) (Finset.mem_univ i)))
      exact aux_sym_5955 _ _ σ _ u u' M mk (aux_sym_10818 ▸ mk') aux_sym_2996.1 (un _ (aux_lem_24486 aux_sym_2996 ad) ((algebraicClosure k ℂ).restrictScalars ℚ) σ _ u'
        (aux_lem_15327 is s2 (algebraicClosure k ℂ).toSubfield fun i => aux_sym_3994 i ▸ mem_algebraicClosure_iff.2 (aux_lem_29301 rk _))
        (fun x r a => aux_sym_8025 x r ((show IsAlgebraic (algebraicClosure k ℂ) x from a).restrictScalars k)) ((g.2.1 _).2 ⟨1, by rwa [one_smul]⟩) mk').1
  exact ⟨N₀, aux_sym_3759, fun p hp n v => h p hp n v.V v.lt v.lt⟩

end aux_sym_6671.aux_sym_3000.aux_sym_2295
