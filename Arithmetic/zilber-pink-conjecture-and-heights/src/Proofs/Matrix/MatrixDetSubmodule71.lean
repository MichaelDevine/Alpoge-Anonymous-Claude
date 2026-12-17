import Proofs.Complex.DetComplexFinset
import Proofs.Matrix.MatrixDetFinrank13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9823.aux_sym_10149
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_3000 aux_sym_6671.L
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 AuxNs104)
open aux_sym_6671.AuxNs64

open IsLocalRing in
theorem aux_lem_4652 {F : ℕ → ℕ} (aux_sym_8744 : aux_sym_4729.AuxStruct114 F) (aux_sym_2616 : aux_sym_2902.aux_sym_10335) (aux_sym_3546 : zmodPrimeDef_12) (aux_sym_10146 : finrankSubmoduleZmodDef_2) (aux_sym_4618 : aux_sym_4729.M.auxDef_5158 F) : aux_sym_4729.M.aux_sym_4453 (aux_sym_4729.aux_sym_8270 F) := fun D 𝔱 ρ M R sd aux_sym_4713 lv => by
  classical
  obtain ⟨E, E', t, i, -, -, aux_sym_801, dg⟩ := complex_eq_lem_572 ρ
  have h_step_10740 := dg _ _ ρ.aux_sym_5619.2.2
  have am : ∀ {S : Subring ℂ}, AuxNs133 S E → AuxNs133 S E' → ∀ σ, ρ.a σ ∈ S := fun a a' σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (of_subring_lem_23 i a a').1 (h_step_10740 ▸ aux_sym_6386 ρ.ω ▸ aux_lem_15355 ρ.ω) _
    rwa [t.apply_symm_apply] at this
  have := aux_sym_8744.aux_sym_78 sd.1
  obtain ⟨M0, aux_sym_7414, aux_sym_2561⟩ := id lv
  have nn : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le sd.2.1.1
  have aux_sym_4639 : ∀ x y, aux_sym_4729.aux_sym_1701 R (E x y) := fun x y => aux_sym_801 x y ▸ aux_sym_4713.2.2.1 _ (x, ())
  have h_step_24099 := aux_sym_8744.aux_lem_18589 aux_sym_4639 i nn
  have aux_sym_6198 : ∀ σ, aux_sym_4729.aux_sym_1701 (F (F (F R))) (ρ.a σ) := fun σ => by
    have := aux_sym_8744.of_matrix_lem_197 (aux_sym_8744.of_matrix_lem_197 h_step_24099 (E' := aux_decl_38 (aux_sym_3395 ρ.ω)) (fun x y => (aux_sym_4729.M.aux_lem_24355 (aux_sym_4713.2.2.2 x y)).up) (by omega)) (fun x y => (aux_sym_4639 x y).up) (by omega)
      (by omega) (t.symm (σ, 0)) (t.symm (σ, 0))
    rwa [aux_sym_6386, h_step_10740, ← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one, diagonal_apply_eq, Function.comp, t.apply_symm_apply] at this
  intro p hp d V l σ
  obtain ⟨v, rfl⟩ : ∃ v : aux_sym_360 p, v.V = V := ⟨⟨V, l⟩, rfl⟩
  have mv : ∀ {b z}, aux_sym_4729.aux_sym_1701 b z → b < p → z ∈ v.V := fun h o => aux_sym_4729.M.aux_mem_lem_463 h p hp o _ l
  have aux_sym_7269 : M < p := by omega
  have a : AuxNs133 v.V.toSubring E := fun x y => mv (aux_sym_4639 x y) (by omega)
  have a' : AuxNs133 v.V.toSubring E' := fun x y => mv (h_step_24099 x y) (by omega)
  have k := mv (aux_sym_4729.AuxNs924.aux_lem_4805 (aux_sym_8744.det_lem_27 (aux_sym_4729.M.complex_lem_243 aux_sym_8744 sd) (by omega))) (by omega)
  have u := fun σ τ => mv (aux_sym_4729.AuxNs924.aux_lem_4805 (aux_sym_8744.aux_lem_13541 (aux_sym_6198 σ) (aux_sym_6198 τ))) (by omega)
  have sp : ∀ j (A B : aux_sym_5046 D.n ℂ), (∀ s ∈ aux_sym_5088 '' (D.aux_sym_5807 M : Set (aux_sym_5527 D.n)), AuxNs133 v.V.toSubring (A * aux_decl_38 s * B)) →
      AuxNs133 v.V.toSubring (A * aux_decl_38 (ad D.L ℚ (Pi.single j 1)) * B) := fun j A B h x y => by
    obtain ⟨S, c, m, q⟩ := aux_sym_4618 D M R sd lv aux_sym_4713.1.2.1 j
    rw [q, show aux_decl_38 (∑ γ ∈ S, c γ • aux_sym_5088 γ) = ∑ γ ∈ S, (c γ : ℂ) • aux_decl_38 (aux_sym_5088 γ) from (map_sum (Rat.castHom ℂ).mapMatrix _ _).trans
      (Finset.sum_congr rfl fun γ _ => Matrix.ext fun _ _ => Rat.cast_mul _ _), Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun γ w => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h _ ⟨γ, (m γ w).1, rfl⟩).smul (mv (aux_sym_4729.M.aux_lem_24355 (m γ w).2) (by omega)) x y
  have := Nat.le_of_dvd M0 aux_sym_7414
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using aux_sym_10448 m h
  refine ⟨fun G _ μ Γ g r => ?_, fun _ d η η' δ co h e c ⟨⟨j, hk⟩, f, q, w⟩ => ?_⟩
  · have aux_sym_3 : ∀ g, μ g⁻¹ = (μ g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    refine ⟨fun β h => ⟨Set.mem_preimage.2 (aux_sym_3 β ▸ aux_mem_lem_2489 k h), fun γ m => ?_, by_contra fun n => aux_lem_28235 k h fun j => sp j _ _ ?_⟩, ?_⟩
    · obtain ⟨γ', b, e⟩ := (g γ).1 m
      exact Set.mem_preimage.2 (by rw [map_mul, e]; exact aux_lem_4168 aux_sym_2616 aux_sym_7414 b h)
    · rintro _ ⟨γ, m, rfl⟩
      obtain ⟨x, e⟩ := r γ m
      obtain ⟨γ', -, b⟩ := (g _).1 (by_contra fun o => n ⟨x, (g x).2 ⟨γ, m, e⟩, o⟩)
      rw [map_mul, map_mul, aux_sym_3, e] at b
      rw [← aux_eq_lem_12289, ← aux_eq_lem_12289]
      exact (congrArg (fun X => AuxNs133 _ (aux_decl_38 X)) b).mpr (aux_lem_15355 _)
    have := Fact.mk hp
    have := aux_sym_6144 (v := v) hp
    let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
    let a₀ := fun τ => (⟨_, am a a' τ⟩ : v.V)
    let E₀ : aux_sym_5046 D.n v.V := of fun x y => ⟨_, a x y⟩
    let E₁ : aux_sym_5046 D.n v.V := of fun x y => ⟨_, a' x y⟩
    have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
    have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
    have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (h_step_10740.trans (by
      simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
    have aux_sym_5284 : ∀ (R : Type) [CommRing R], (aux_sym_9261 D.L R).det = (aux_sym_9261 D.L ℤ).det := fun R _ => (Int.cast_det _).symm
    obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := finrank_submodule_eq_zero_of_det_lem ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
      (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
      ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
        have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
          nu (sub_ne_zero.2 (ρ.aux_sym_5619.1.ne n)) (u _ _) ((aux_lem_21176 (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
        exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
      (aux_eq_lem_11208 ρ _) (fun z => nu (det_ne_zero_lem_7 D.mem) k (by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((aux_sym_5284 _).symm.trans z)
        rw [aux_sym_5284, e, Int.cast_mul, Int.cast_natCast]; exact aux_sym_10448 (intCast_mem _ m) l))
    obtain ⟨ln, S, s1, s2⟩ := aux_sym_10146 _ p _ W (by omega) aux_eq_lem_13520 aux_sym_3055 aux_sym_2416
    have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have aux_sym_5119 : ∀ {B B' : aux_sym_5046 D.n ℤ} {β β'}, aux_sym_3395 B = (p : ℚ) • β → aux_sym_3395 B' = (p : ℚ) • β' → aux_sym_3395 (Bᵀ * aux_sym_9261 D.L ℤ * B') = (p ^ 2 : ℚ) • (βᵀ * aux_sym_9261 D.L ℚ * β') :=
      fun {B B' β β'} e e' => by
        rw [aux_eq_lem_7136, aux_eq_lem_7136, show aux_sym_3395 Bᵀ = (aux_sym_3395 B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, pow_two]; rfl
    let AuxStruct245 := fun β s => μ β ∈ ρ.H v.V p M σ ∧ ∃ B, aux_sym_3395 B = (p : ℚ) • μ β ∧ aux_sym_2711 (p ^ 2) (Bᵀ * aux_sym_9261 D.L ℤ * B) 0 ∧
      ∃ u : aux_sym_3583 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u
    have A : ∀ β, μ β ∈ ρ.H v.V p M σ → ∃ s ∈ S, AuxStruct245 β s := fun β h => by
      obtain ⟨b, -, -, e, n⟩ := aux_sym_10874.1 h
      obtain ⟨-, aux_sym_8407, aux_sym_6691, -, ⟨B, eB⟩, -⟩ := aux_iff_lem_2089.1 b
      have o : Bᵀ * aux_sym_9261 D.L ℤ * B = (p : ℤ) ^ 2 • aux_sym_9261 D.L ℤ := aux_lem_3805 (by rw [aux_sym_5119 eB eB, L.aux_sym_10576.aux_sym_9261 aux_sym_6691.1 aux_sym_8407, aux_sym_7850]; push_cast; rfl)
      let x := fun j i => (B i j : ZMod p)
      have x0 : ∀ j j', x j ⬝ᵥ aux_sym_9261 D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
        simpa [mul_apply, mulVec, dotProduct, aux_sym_9261, x, -zsmul_eq_mul] using congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
      have aux_sym_2158 : B.map Int.cast = (p : ℂ) • aux_decl_38 (μ β) := (aux_sym_6386 B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp)
      have aux_sym_5634 : ∀ j, x j ∈ W := fun j => aux_sym_9490 _ (funext fun y => by
        have := (aux_lem_21176 ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
          have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : aux_sym_5046 D.n ℂ) =
              (p : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * aux_decl_38 (μ β) : aux_sym_5046 D.n ℂ) := by
            rw [← mul_smul_comm, ← aux_sym_2158, sub_mul, smul_mul_assoc, one_mul]
          simpa [mul_apply, a₀] using congrFun₂ this y j)) (aux_sym_10448 (e y j) l))
        simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
      obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
        rw [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * aux_decl_38 (μ β) y j by simpa [e] using congrFun₂ aux_sym_2158 y j)]
        exact intCast_mem _ _
      obtain ⟨s, m, c, e⟩ := s2 _ (aux_sym_5634 j) (x0 j j) x1
      choose c' e' using fun j' => ln _ (aux_sym_5634 j) _ (aux_sym_5634 j') x1 (x0 j j) (x0 j j') (x0 j' j')
      have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨s, m, h, B, eB, fun y y' => ⟨aux_sym_9261 D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
        fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
    have B : ∀ β β' s, AuxStruct245 β s → AuxStruct245 β' s → AuxNs133 v.V.toSubring (aux_decl_38 ((μ β)⁻¹ * μ β')) := by
      rintro β β' s ⟨h, B, e, b⟩ ⟨-, B', e', b'⟩
      choose Z z using aux_sym_3546 _ p _ B B' s hp (by omega) aux_eq_lem_13520 (by rintro _ (rfl | rfl); exacts [b, b'])
      have o : aux_sym_3395 (of Z) = (μ β)ᵀ * aux_sym_9261 D.L ℚ * μ β' := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
        simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (aux_sym_5119 e e') x y))
      refine aux_sym_5653 k ?_
      have := aux_lem_15355 (S := v.V.toSubring) (of Z)
      rwa [o, aux_eq_lem_12289, aux_eq_lem_12289, show aux_decl_38 (aux_sym_9261 D.L ℚ) = aux_sym_9261 D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
        show aux_decl_38 (μ β)ᵀ = (aux_decl_38 (μ β))ᵀ from rfl, ← aux_eq_lem_1869 h.1, mul_assoc, ← aux_eq_lem_12289] at this
    choose! y hy using fun s (h : ∃ β, AuxStruct245 β s) => h
    refine ⟨S.image y, Finset.card_image_le.trans s1, fun β h => ?_⟩
    obtain ⟨s, m, c⟩ := A β h
    have c' := hy s ⟨β, c⟩
    obtain ⟨γ, b, e⟩ := aux_lem_24660 hp (Nat.coprime_of_lt_prime M0.ne' aux_sym_7269 hp).symm (j := 1) (j' := 1) ((pow_one p).symm ▸ c'.1.1)
      ((pow_one p).symm ▸ h.1) (aux_lem_4045 c'.1.2.1 (aux_lem_5075 h.2.1)) (B _ _ s c' c) (B _ _ s c c')
    exact ⟨_, Finset.mem_image_of_mem y m, (g _).2 ⟨γ, b, by rw [map_mul, aux_sym_3, e, ← mul_assoc, aux_eq_lem_14076 c'.1.1, one_mul]⟩⟩
  obtain rfl := inv_eq_right_inv e
  choose x hx using aux_sym_5908.complex_eq_lem_225 ρ.wt (aux_lem_11211 hk) fun τ => (Submodule.span_le (p := LinearMap.eqLocus (aux_decl_38 δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (aux_eq_lem_2452 δ _).symm.trans (congrArg aux_sym_135 ((eq_of_matrix_lem_481 δ a).trans (congrArg aux_sym_8218 (f a m))))) (ρ.tor τ)
  have h_step_18751 := dg _ _ hx
  have aux_sym_10462 : ∀ j, v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) := fun j =>
    w _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (hx j)
  obtain ⟨c1, c2, -⟩ := conj i (w := fun j => if σ = (t j).1 then 1 - ((t j).2.1 : ℤ) else 0) (fun j => by
    have := (t j).2.2
    split_ifs <;> omega) rfl hp a a' hk h_step_18751 fun j => aux_sym_10462 _
  obtain ⟨-, h1, h2, h3, -⟩ := aux_iff_lem_2089.1 hk
  have q' := aux_lem_10507 (show Eqv p (M * d * d) δ 1 by rwa [mul_assoc, ← pow_two]) (aux_iff_lem_2089.1 h).2.2.2.2.1.choose_spec (aux_iff_lem_2089.1 h).2.2.2.2.2.choose_spec
  rw [mul_one, e] at q'
  have r := (of_prime_coprime_lem_5 (v := v) hp co h).le aux_le_lem_4959
  have r' := (of_prime_coprime_lem_5 (v := v) hp co (aux_lem_33225 h)).le aux_le_lem_4959
  refine aux_sym_10874.2 ⟨of_prime_coprime_lem_4 hp v co h (aux_lem_33225 h) (aux_iff_lem_2089.2 ⟨hp.pos, h1, h2, h3, aux_lem_2171 hp hk c1, aux_lem_2171 hp (aux_lem_33225 hk) c2⟩) (aux_sym_1308.symm ▸ q'), q',
    (c.mul_left ?_).mul_left (aux_lem_7938 h c), ?_, fun m => ?_⟩
  · refine Matrix.map_injective (f := (Rat.cast : ℚ → ℂ)) Rat.cast_injective ((aux_eq_lem_12289 ..).trans (Eq.trans ?_ (aux_eq_lem_12289 ..).symm))
    exact aux_sym_5908.aux_eq_lem_4159 ρ.e fun j => by simp only [aux_sym_6386, ← mulVec_mulVec, ρ.aux_sym_5619.2.2, hx, mulVec_smul, smul_smul, mul_comm]
  · rw [aux_eq_lem_12289, aux_eq_lem_12289, ← mul_assoc, ← mul_assoc, aux_eq_lem_5048 c, mul_assoc (aux_decl_38 η), dg (_ * aux_decl_38 δ) (fun j => x j * (ρ.a j.1 - ρ.a σ)) fun j => by
      simp only [← mulVec_mulVec, hx, mulVec_smul, sub_mulVec, ρ.aux_sym_5619.2.2, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]]
    refine (r.mul ((of_subring_lem_23 i a a').2 fun j => ?_)).mul r'
    by_cases o : σ = (t j).1
    · simp [o]
    · exact mul_mem (aux_mem_lem_1664 (by simp [aux_sym_10462, o])) (sub_mem (am a a' _) (am a a' _))
  · have := (r'.mul m).mul r
    rw [← aux_eq_lem_12289, ← aux_eq_lem_12289, mul_assoc, mul_assoc, aux_eq_lem_14076 h, mul_one, ← mul_assoc, aux_eq_lem_14076 h, one_mul, h_step_18751, of_subring_lem_23 i a a'] at this
    refine nu (Nat.cast_ne_zero.2 hp.ne_zero) (aux_mem_lem_1664 ?_) l
    simpa [aux_sym_10462] using aux_sym_4613 (this (t.symm (σ, 2)))

end aux_sym_6671.aux_sym_9823.aux_sym_10149
