import Proofs.NumberField.NumberFieldDerivationMvpoly68
import Proofs.Derivation.DerivationMvpolyPoly77
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation46

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.AuxNs2828
open NumberField aux_sym_6671.AuxNs6498 aux_sym_1752 aux_sym_9640 Subring aux_sym_6671.AuxNs462.T IsLocalRing

theorem aux_lem_29073 {K : Type} [Field K] [NumberField K] (U : ValuationSubring K) (h : U ≠ ⊤) {x : K} (m : x ∈ U) :
    ∃ a s : 𝓞 K, (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ U ∧ x = a / s := by
  set f : 𝓞 K →+* U := (algebraMap _ K).codRestrict U.toSubring fun a => mem_of_alg_hom_lem_6 (R := ℤ) a.2 U fun n => by simp
  have aux_sym_3308 : ∀ s, s ∉ (maximalIdeal U).comap f → (algebraMap _ K s)⁻¹ ∈ U := fun s hs => (U.valuation_le_one_iff _).mp (by
    rw [map_inv₀, show U.valuation (algebraMap _ K s) = 1 from (U.valuation_eq_one_iff (f s)).mp (of_not_not hs), inv_one])
  have ne : (maximalIdeal U).comap f ≠ ⊥ := fun e => h <| eq_top_iff.mpr fun x _ => by
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    rw [div_eq_mul_inv]; exact mul_mem (f a).2 (aux_sym_3308 s fun m => nonZeroDivisors.ne_zero hs (e.le m))
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨_, inferInstance, ne⟩
  obtain ⟨a, s, hs, rfl⟩ := (ValuationSubring.eq_of_le_of_ne_top (P.valuationSubringAtPrime K)
    (by rintro x ⟨a, s, hs, rfl⟩; exact mul_mem (f a).2 (aux_sym_3308 s hs)) h).ge m
  exact ⟨a, s, fun e => hs (by rw [show s = 0 from Subtype.ext e]; exact zero_mem _), aux_sym_3308 s hs, (div_eq_mul_inv _ _).symm⟩
theorem aux_sym_8597 {O A : Type} (K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra K ℂ] (V : ValuationSubring ℂ) [CommRing A] [IsDomain A] [Algebra O A] [Algebra.FiniteType O A] {g : O →+* ℂ}
    (j : Function.Injective g) (u : ∀ a, g a ∈ V) (w : ∀ a ∈ maximalIdeal O, V.valuation (g a) < 1) (i : Function.Injective (algebraMap O A))
    {I : Ideal A} (n : I ≠ ⊤) : ∃ x : A →+* ℂ, (∀ a ∈ I, x a = 0) ∨
      (∀ o, x (algebraMap O A o) = g o) ∧ ∀ a, x a ∈ V ∧ (a ∈ I → V.valuation (x a) < 1) := by
  obtain ⟨m, hm, l⟩ := I.exists_le_maximal n
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  by_cases c : algebraMap O A π ∈ m
  · let _ := g.toAlgebra
    have : FaithfulSMul O ℂ := (faithfulSMul_iff_algebraMap_injective ..).mpr j
    obtain ⟨x, -, hx⟩ := AuxNs462.T.lift V u w hπ m c ⊥ bot_le fun h => hπ.ne_zero (i (h.trans (map_zero _).symm))
    exact ⟨x, .inr ⟨x.commutes, fun a => ⟨(hx a).1, fun h => (hx a).2.2.2 (l h)⟩⟩⟩
  obtain ⟨x, h⟩ := aux_sym_2053 (O := O) K m fun o h => by_contra fun z => by
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible z hπ
    rw [map_mul, map_pow, Ideal.unit_mul_mem_iff_mem _ (u.isUnit.map _)] at h
    exact c (hm.isPrime.mem_of_pow_mem _ h)
  exact ⟨x, .inl fun a u => h a (l u)⟩

variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {y : aux_sym_3583 D.n ℝ} {S S' T : Subring W.F} {O O' : Subring ℂ}
  {L M M' d l N : ℕ} {α : aux_sym_5046 D.n ℚ} {i i' : Fin (C.r 3)} {H : aux_sym_7836.AuxNs4060 s.N l}
theorem aux_ne_zero_lem_1071 (o : W.AuxNs231 O M i S) : ∃ h, ∃ m : h ∈ W.aux_sym_5530 (W.Z ⊤ i), h ∈ W.AuxNs34 M ∧ h ≠ 0 ∧ h⁻¹ ∈ W.aux_sym_5530 (S ⊔ aux_sym_2745 W.F ⊤) ∧ S ≤ aux_sym_7481 _ h m := by
  obtain ⟨-, -, h, a, b, c, e⟩ := o
  obtain ⟨n, u⟩ := e 1 (one_mem _)
  exact ⟨h, aux_le_lem_8333 (le_of_subring_complex_lem_2 le_top) (IsIntegral.of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ u)), a, b,
    aux_le_lem_8333 (sup_le_sup_left (aux_le_lem_7153 le_top) _) c, fun x m => let ⟨n, u⟩ := e x m; ⟨_, aux_le_lem_8333 (le_of_subring_complex_lem_2 le_top) u⟩⟩
theorem ring_hom_comap_le_lem (h : aux_sym_2745 W.F O ≤ T) : aux_sym_2745 W.F O ≤ T.comap (W.π α : W.F →+* W.F) :=
  aux_le_lem_7038 fun c m => h (((W.π α).commutes c).symm ▸ aux_sym_3826 m :)
variable (A : W.AuxNs5052 H N)
include A
theorem aux_lem_31094 (k : aux_sym_10430 D D d α) (o : W.AuxNs231 O M i S) (o' : W.AuxNs231 O' M' i' S') (n : W.ζ 1 i ≠ 0) (n' : W.ζ 1 i' ≠ 0) (f' : ∀ l, W.f i' l ∈ S')
    (hL : AuxNs1460 L) (e : M ∣ L) (e' : M' * d ^ 2 ∣ L) (r : S ≤ T) (r' : W.pS α S' ≤ T) (v : T ≤ W.AuxNs34 L)
    (w : T ≤ W.aux_sym_5530 (S ⊔ W.pS α S' ⊔ aux_sym_2745 W.F ⊤)) : W.AuxNs231 ⊤ L i T := by
  obtain ⟨h, m, hl, h0, hi, ha⟩ := aux_ne_zero_lem_1071 o
  obtain ⟨g, m', aux_sym_8265, aux_sym_6713, gi, ga⟩ := aux_ne_zero_lem_1071 o'
  have z := A.aux_ne_zero_lem_500 k n'
  have aux_sym_3848 := div_ne_zero z n
  have h_step_51540 := (A.val d α k i i').1
  have aux_sym_7965 := aux_le_lem_1040 ((mul_dvd_mul_right o'.1.2 _).trans e') (A.aux_mem_lem_792 k i i')
  have aux_sym_6886 : ∀ a ∈ W.aux_sym_5530 (S' ⊔ aux_sym_2745 W.F ⊤), W.π α a ∈ W.aux_sym_5530 (T ⊔ aux_sym_2745 W.F ⊤) := fun a => mem_of_ring_hom_lem_18 (W.π α : W.F →+* W.F) fun _ t => aux_le_lem_7668
    (sup_le (map_le_iff_le_comap.1 (r'.trans le_sup_left)) (ring_hom_comap_le_lem le_sup_right) t)
  have h_step_15115 := aux_sym_6886 _ (aux_le_lem_8333 (aux_sym_3820 le_sup_right fun l => le_sup_left (a := S') (f' l)) (A.val d _ (aux_lem_33225 k) i' i).1)
  rw [(A.aux_sym_7843 d α d _ k (aux_lem_33225 k)).1, aux_eq_lem_14076 k, ← inv_div] at h_step_15115
  have aux_sym_874 : ∀ a ∈ W.aux_sym_5530 (W.Z ⊤ i'), W.π α a ∈ aux_sym_7481 _ _ h_step_51540 := fun a u => aux_le_lem_1582 h_step_51540 le_rfl (mem_of_ring_hom_lem_18 (W.π α : W.F →+* W.F) (fun _ t => aux_le_lem_7668
    (aux_sym_3820 (ring_hom_comap_le_lem ((le_sup_left.trans aux_le_lem_7668).trans (aux_le_lem_1737 h_step_51540))) (fun l => ⟨1, by
      convert (A.val d α k i l).1 using 1
      rw [RingHom.coe_coe, A.aux_eq_lem_4550 k]; field_simp⟩) t)) u)
  generalize W.ζ α i' / W.ζ 1 i = ω at *
  obtain ⟨t, aux_sym_7426⟩ := aux_sym_874 g m'
  have aux_sym_4746 : W.π α g ≠ 0 := (map_ne_zero _).2 aux_sym_6713
  have aux_sym_10576 := mul_mem m (mul_mem h_step_51540 aux_sym_7426)
  have aux_sym_1850 : ∀ x, x ≠ 0 → ∀ b ∈ W.aux_sym_5530 (W.Z ⊤ i), h * (ω * (ω ^ t * W.π α g)) = b * x → x⁻¹ ∈ aux_sym_7481 _ _ aux_sym_10576 := fun x x0 b u q =>
    ⟨1, by rwa [pow_one, q, mul_inv_cancel_right₀ x0]⟩
  refine ⟨hL, v, _, mul_mem (aux_le_lem_1040 e hl) (mul_mem aux_sym_7965 (mul_mem (pow_mem aux_sym_7965 t) (aux_le_lem_1040 e' (A.aux_mem_lem_1327 k aux_sym_8265)))), by simp [*], ?_, fun a u => ?_⟩
  · rw [mul_inv, mul_inv, mul_inv, ← inv_pow, ← map_inv₀]
    exact mul_mem (aux_le_lem_8333 (sup_le_sup_right r _) hi) (mul_mem h_step_15115 (mul_mem (pow_mem h_step_15115 t) (aux_sym_6886 _ gi)))
  obtain ⟨q, u⟩ := aux_le_lem_1582 aux_sym_10576 (sup_le (sup_le (ha.trans (aux_le_lem_1628 m h0 (aux_le_lem_1737 aux_sym_10576) (aux_sym_1850 h h0 _ (mul_mem h_step_51540 aux_sym_7426) (mul_comm _ _)))) (by
    rintro _ ⟨b, u, rfl⟩
    obtain ⟨q, u⟩ := ga u
    convert mul_mem (pow_mem (aux_sym_1850 _ aux_sym_4746 _ (mul_mem m (mul_mem h_step_51540 (pow_mem h_step_51540 t))) (by ring)) q)
      (aux_le_lem_1628 h_step_51540 aux_sym_3848 (aux_le_lem_1737 aux_sym_10576) (aux_sym_1850 ω aux_sym_3848 _ (mul_mem m aux_sym_7426) (by ring)) (aux_sym_874 _ u)) using 1
    rw [map_mul, map_pow, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ aux_sym_4746), RingHom.coe_coe]))
    ((le_sup_left.trans aux_le_lem_7668).trans (aux_le_lem_1737 aux_sym_10576))) (w u)
  exact ⟨q, by rw [pow_succ', mul_assoc]; exact mul_mem aux_sym_10576 u⟩
theorem aux_ne_zero_lem_565 (m : y ∈ D.X) (n : W.ζ 1 i ≠ 0) (h : ∀ l, W.f i l ∈ W.L y) : C.θ 3 y i ≠ 0 := fun e => by
  obtain ⟨j, z⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  exact (A.aux_lem_22957 m z i).aux_sym_82 (div_ne_zero n ((A.reg y m j).1 z).1) (by rw [aux_sym_1752.f, inv_div]; exact h j) (by rw [e, zero_div])
omit A

theorem aux_sym_6101 (pt : AuxNs189) (aux_sym_8472 : auxDef_5913) : ringHomSubringDef_5 := fun D C s K W _ H N A p _ v P j d α Q G w k le hG F _ O z h_step_56103 h_step_21575 ⟨l₁, n₁⟩ => by
  have := Nonempty.intro l₁
  obtain ⟨l₀, aux_sym_4537⟩ := Finite.exists_max fun l => O.valuation (z (G l))
  have n₀ : z (G l₀) ≠ 0 := fun e => n₁ (by simpa [e] using aux_sym_4537 l₁)
  have i0 : ∀ l, O.valuation (z (G l) / z (G l₀)) ≤ 1 := fun l => by rw [map_div₀]; exact div_le_one_of_le₀ (aux_sym_4537 l) zero_le
  suffices h : ∃ T ∈ C.𝒯 3, ∀ l ∈ T, ¬ O.valuation (z (G l) / z (G l₀)) < 1 from h.imp fun T h => ⟨h.1, fun l m =>
    have e := (i0 l).eq_of_not_lt (h.2 l m)
    ⟨fun u => by simp [u] at e, fun l' => (O.valuation_le_one_iff _).1 (by
      rw [← div_div_div_cancel_right₀ n₀, map_div₀, e, div_one]; exact i0 l')⟩⟩
  obtain ⟨Q', z', hz⟩ := aux_sym_9810 z
  have mem : ∀ b c : Q, z c ≠ 0 → z b / z c ∈ O → b.1 / c.1 ∈ (O.toSubring.comap z').map Q'.subtype := fun b c n u =>
    let ⟨h, e⟩ := hz b c n; ⟨⟨_, h⟩, mem_comap.2 (e ▸ u), rfl⟩
  have := A.fin.1
  have : NumberField K := {}
  let q : K →+* aux_sym_4014 := (algebraMap K ℂ).codRestrict aux_sym_4014 fun a => mem_algebraicClosure_iff.2 (of_complex_lem_130 A a.2)
  let κ := (algebraMap aux_sym_4014 W.F).comp q
  have hκ : ∀ a : 𝓞 K, κ a = W.κ a := fun a => (A.fin.2.2.2 a _ rfl).symm
  let U := v.V.comap (algebraMap K ℂ)
  have iU : ∀ a : 𝓞 K, (a : K) ∈ U := fun a => mem_of_alg_hom_lem_6 (R := ℤ) a.2 U fun n => by simp
  have aux_sym_6170 : U ≠ ⊤ := fun e => (U.mem_nonunits_iff_or.mp ((comap_iff_of_ring_hom_lem_3 v.V _ (p : K)).mpr (by simpa using v.lt))).elim
    (Nat.cast_ne_zero.mpr P.pr.1.ne_zero) (· (e.ge trivial))
  have := aux_sym_7164 U aux_sym_6170
  let _ : Algebra U W.F := (κ.comp U.subtype).toAlgebra
  let E : Option (_ ⊕ _) → W.F := fun o => o.elim (W.h (W.i j) j 1)⁻¹ (Sum.elim (W.f (W.i j)) fun l => W.π α (W.f l₀ l))
  let B := Algebra.adjoin U (Set.range E)
  have : Algebra.FiniteType U B := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range E, rfl⟩)
  have eB : ∀ o, E o ∈ B.toSubring := fun o => Algebra.subset_adjoin ⟨o, rfl⟩
  have aux_sym_9652 : ∀ T, (∀ o : U, κ o ∈ T) → W.S j ≤ T → (∀ l, W.π α (W.f l₀ l) ∈ T) → B.toSubring ≤ T := fun T a b c => by
    rw [Algebra.adjoin_eq_ring_closure]
    refine closure_le.2 (Set.union_subset (Set.range_subset_iff.2 a) ?_)
    rintro _ ⟨_ | l | l, rfl⟩
    exacts [b (A.aux_sym_9409.1 le_rfl).2.2, b (A.aux_mem_lem_1739 l), c l]
  have aux_sym_7659 : W.S j ≤ B.toSubring := A.aux_sym_9409.2 ⟨⟨fun a => hκ a ▸ B.algebraMap_mem ⟨a, iU a⟩, fun l => eB (some (.inl l))⟩, by
    have := B.algebraMap_mem ⟨(N : K)⁻¹, (v.V.valuation_le_one_iff _).1 (by simp [aux_sym_6251 P])⟩
    rwa [show algebraMap U W.F _ = κ (N : K)⁻¹ from rfl, map_inv₀, map_natCast] at this, eB none⟩
  have aux_sym_4746 : (G l₀).1 ≠ 0 := fun e => n₀ (by rw [show G l₀ = 0 from Subtype.ext e, map_zero])
  have g : ∀ l, W.π α (W.f l₀ l) = (G l).1 / (G l₀).1 := fun l => by
    rw [A.aux_eq_lem_4550 k, hG, hG, mul_div_mul_left _ _ (left_ne_zero_of_mul (hG l₀ ▸ aux_sym_4746))]
  have h_step_3633 : W.ζ 1 l₀ ≠ 0 := fun e => by simpa [aux_sym_1752.f, e, aux_sym_4746] using g l₀
  have h_step_2207 := aux_sym_9652 _ (fun o => by
    obtain ⟨a, b, aux_sym_3389, bi, e⟩ := aux_lem_29073 U aux_sym_6170 o.2
    have u := h_step_21575 ⟨_, le (A.aux_mem_lem_64 b)⟩ b rfl ((v.V.valuation_eq_one_iff ⟨_, iU b⟩).1 (.of_mul_eq_one ⟨_, bi⟩ (Subtype.ext
      ((map_mul (algebraMap K ℂ) _ _).symm.trans (by rw [mul_inv_cancel₀ aux_sym_3389]; rfl)))))
    rw [e, map_div₀, hκ, hκ]
    exact mem ⟨_, le (A.aux_mem_lem_64 a)⟩ ⟨_, le (A.aux_mem_lem_64 b)⟩ (fun e => by simp [e] at u) ((O.valuation_le_one_iff _).1 (by
      rw [map_div₀, u, div_one]; exact (O.valuation_le_one_iff _).2 (h_step_56103 _ (A.aux_mem_lem_64 a)))))
    (fun a m => div_one a ▸ mem ⟨a, le m⟩ 1 (by simp) (by simpa using h_step_56103 ⟨a, le m⟩ m))
    fun l => g l ▸ mem _ _ n₀ ((O.valuation_le_one_iff _).1 (i0 l))
  have h_step_36986 : B.toSubring ≤ Q' := fun a m => let ⟨b, _, e⟩ := h_step_2207 m; e ▸ b.2
  let r : B →+* O := (z'.comp (inclusion h_step_36986)).codRestrict O fun a =>
    let ⟨b, u, e⟩ := h_step_2207 a.2; (congrArg z' (Subtype.ext e : b = inclusion h_step_36986 a) ▸ mem_comap.1 u :)
  have h_step_6184 : ∀ l, O.valuation (z (G l) / z (G l₀)) < 1 → (⟨_, eB (some (.inr l))⟩ : B) ∈ (maximalIdeal O).comap r := fun l h =>
    (O.valuation_lt_one_iff _).2 ((congrArg O.valuation ((congrArg z' (Subtype.ext (g l))).trans (hz _ _ n₀).snd)).trans_lt h)
  obtain ⟨x, hx⟩ := aux_sym_8597 (O := U) (A := B) K v.V (g := (algebraMap K ℂ).comp U.subtype) ((algebraMap K ℂ).injective.comp Subtype.val_injective)
    (fun a => a.2) (fun a h => (comap_iff_of_ring_hom_lem_3 v.V _ a.1).mp ((U.valuation_lt_one_iff a).mp h)) (fun _ _ h => Subtype.ext (κ.injective (congrArg Subtype.val h)))
    (Ideal.comap_ne_top r (maximalIdeal.isMaximal O).ne_top)
  obtain ⟨σ, y, hy⟩ := (pt D C s K W _ H N A j).1 ⊤ (3 * d ^ 2) B.toSubring x aux_sym_7659 (aux_lem_31094 A k (aux_lem_18356 A P).aux_sym_10587 (O' := ⊤)
    (S' := closure (Set.range (W.f l₀))) ⟨aux_lem_7786, closure_le.2 (Set.range_subset_iff.2 (A.aux_mem_lem_728 dvd_rfl _)), 1, one_mem _, one_ne_zero,
      by rw [inv_one]; exact one_mem _, fun a m => ⟨0, by rw [one_pow, one_mul]; exact aux_le_lem_7668 (le_sup_right (a := aux_sym_2745 W.F ⊤) m)⟩⟩ (A.aux_sym_1398 j) h_step_3633
    (fun l => Subring.subset_closure ⟨l, rfl⟩) ⟨by have := k.1; positivity, dvd_mul_right _ _⟩ (dvd_mul_right _ _) dvd_rfl aux_sym_7659
    (map_le_iff_le_comap.2 (closure_le.2 (Set.range_subset_iff.2 fun l => eB (some (.inr l)))))
    (aux_sym_9652 _ (fun o => aux_le_lem_8342 (aux_sym_3826 (O := ⊤) trivial)) (A.aux_le_lem_10060 (dvd_mul_right _ _)) fun l => A.aux_mem_lem_1327 k (A.aux_mem_lem_728 dvd_rfl _ l))
    ((aux_sym_9652 _ (fun o => le_sup_right (b := aux_sym_2745 W.F ⊤) (aux_sym_3826 trivial)) (le_sup_left.trans le_sup_left) fun l =>
      (le_sup_right.trans le_sup_left : W.pS α _ ≤ _) ⟨_, Subring.subset_closure (Set.mem_range_self l), rfl⟩).trans aux_le_lem_7668))
  have m := aux_mem_lem_1993 k hy.aux_sym_208
  have ev := fun l => (A.pull d α k y hy.aux_sym_208 _ _).1 (hy ⟨_, eB (some (.inr l))⟩)
  have t0 := aux_ne_zero_lem_565 A m h_step_3633 fun l => (ev l).aux_sym_208
  have aux_sym_502 : ∀ l, x ⟨_, eB (some (.inr l))⟩ = σ (_ / _) := fun l => σ.symm_apply_eq.1 ((ev l).aux_lem_361 (A.aux_lem_22957 m t0 l))
  obtain hx | ⟨aux_sym_4435, hx⟩ := hx
  · obtain ⟨T, hT, u⟩ := (C.base 3 three_pos dvd_rfl).1.model.aux_sym_4076 _ m
    exact ⟨T, hT, fun l a b => u (Finset.prod_eq_zero a (by simpa [t0] using (aux_sym_502 l).symm.trans (hx _ (h_step_6184 l b))))⟩
  have fx : ∀ o : U, σ o.1 = o.1 := fun o =>
    (σ.symm_apply_eq.1 ((hy ⟨_, B.algebraMap_mem o⟩).aux_lem_361 (A.aux_lem_23390 hy.aux_sym_208 (q o)))).symm.trans (aux_sym_4435 o)
  have fx : aux_sym_34 K σ := fun a u => (U.mem_or_inv_mem ⟨a, u⟩).elim (fun h => fx ⟨_, h⟩) fun h =>
    inv_injective ((map_inv₀ σ a).symm.trans (fx ⟨_, h⟩))
  obtain ⟨y', u, mk, -⟩ := aux_lem_19665 A fx hy.aux_sym_208
  obtain ⟨Ψ, t⟩ := A.act σ y y' u fx mk
  obtain ⟨ε, hε⟩ := ring_hom_exists_lem (S := W.S j) (y := y') v fun a b => ⟨_, (hx ⟨a, aux_sym_7659 b⟩).1, by
    have := (t.lv 3 aux_lem_7786 a).2 (A.aux_le_lem_10060 dvd_rfl b) y y' u _ mk aux_sym_6933 (hy ⟨a, aux_sym_7659 b⟩)
    rw [show Ψ a = a from aux_lem_32682 A fx t b] at this
    exact σ.apply_symm_apply (x _) ▸ this⟩
  obtain ⟨_, u', mk', cg⟩ := aux_lem_19665 A fx m
  obtain ⟨β, h_step_21579, -, rfl⟩ := (aux_sym_8472 D C σ d α y y' u k mk).1 _ u' mk'
  obtain ⟨i, -, -, aux_sym_6589, T, hT, hu⟩ := P.aux_sym_2926 d β y' h_step_21579 ⟨_, A.aux_sym_78 hε⟩
  obtain ⟨-, -, c, c0, e⟩ := (C.ex 3 σ three_pos dvd_rfl (fx _ A.fin.2.1)).2 _ _ _ mk' cg
  refine ⟨T, hT, fun l a b => (hu l a).not_lt (((map_mul _ _ _).trans_le (mul_le_of_le_one_right'
    ((v.V.valuation_le_one_iff _).2 (aux_sym_6589 l₀)))).trans_lt ((hx _).2 (h_step_6184 l b)) |>.trans_eq' (congrArg _ ?_))⟩
  have := (map_ne_zero σ).2 t0
  rw [aux_sym_502, congrFun e l, congrFun e l₀, map_div₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

end aux_sym_6671.aux_sym_2206.AuxNs2828
