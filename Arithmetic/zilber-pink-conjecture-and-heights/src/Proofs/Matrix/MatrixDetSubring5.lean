import Proofs.Complex.DetComplexFinset
import Proofs.Matrix.MatrixDetSubmoduleEq46

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs693.X
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000 aux_sym_6671.L aux_sym_6671.aux_sym_9823.aux_sym_10149
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv AuxNs104 aux_sym_3395 aux_decl_38)

theorem aux_lem_30177 {F : ℕ → ℕ} {𝒮 : aux_sym_10109} (aux_sym_8744 : aux_sym_4729.AuxStruct114 F) (aux_sym_2616 : aux_sym_2902.aux_sym_10335) (aux_sym_4618 : auxDef_5158) (aux_sym_3546 : zmodPrimeDef_12) (aux_sym_10146 : finrankSubmoduleZmodDef_2) (aux_sym_8874 : aux_sym_4729.M.auxDef_5158 F) (nb : aux_sym_4729.M.aux_sym_4453 F)
    (tor : aux_sym_4729.M.auxDef_11570 F) : aux_sym_4729.M.auxDef_144 (aux_sym_4729.aux_sym_8270 F) 𝒮 := fun D 𝔱 ρ C M T o m R aux_sym_4713 aux_sym_5578 => by
  classical
  have one := aux_sym_4713.1
  have is := aux_sym_5578.is
  obtain ⟨sd, -, aux_sym_8942, -⟩ := aux_sym_5578.sz
  obtain ⟨M0, aux_sym_7414, aux_sym_2561⟩ := id aux_sym_8942
  have aux_sym_1530 := one.2.1
  obtain ⟨E, E', t, i, h_step_43461, h_step_4581, aux_sym_801, dg⟩ := complex_eq_lem_572 ρ
  have h_step_10740 := dg _ _ ρ.aux_sym_5619.2.2
  have dq : ∀ {S : Subring ℂ} {X : aux_sym_5046 D.n ℂ} {l : _ → ℂ}, AuxNs133 S E → AuxNs133 S E' → (∀ j, X *ᵥ ρ.e j = l j • ρ.e j) → AuxNs133 S X → ∀ j, l j ∈ S :=
    fun a a' e h j => t.apply_symm_apply j ▸ (of_subring_lem_23 i a a').1 (dg _ _ e ▸ h) (t.symm j)
  have := aux_sym_8744.aux_sym_78 sd.1
  have n0 : D.n ≤ R := sd.2.1.1
  have nn : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le n0
  have aux_sym_4639 : ∀ x y, aux_sym_4729.aux_sym_1701 R (E x y) := fun x y => aux_sym_801 x y ▸ aux_sym_4713.2.2.1 _ (x, ())
  have h_step_24099 := aux_sym_8744.aux_lem_18589 aux_sym_4639 i nn
  have aux_sym_6198 : ∀ σ, aux_sym_4729.aux_sym_1701 (F (F (F R))) (ρ.a σ) := fun σ => by
    have := aux_sym_8744.of_matrix_lem_197 (aux_sym_8744.of_matrix_lem_197 h_step_24099 (E' := aux_decl_38 (aux_sym_3395 ρ.ω)) (fun x y => (aux_sym_4729.M.aux_lem_24355 (aux_sym_4713.2.2.2 x y)).up) (by omega)) (fun x y => (aux_sym_4639 x y).up) (by omega)
      (by omega) (t.symm (σ, 0)) (t.symm (σ, 0))
    rwa [aux_sym_6386, h_step_10740, ← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one, diagonal_apply_eq, Function.comp, t.apply_symm_apply] at this
  have mv : ∀ {p} {v : aux_sym_360 p} {b z}, p.Prime → aux_sym_4729.aux_sym_1701 b z → b < p → z ∈ v.V := fun hp h o => aux_sym_4729.M.aux_mem_lem_463 h _ hp o _ (aux_sym_360.lt _)
  have fr : ∀ p (v : aux_sym_360 p), p.Prime → aux_sym_4729.aux_sym_8270 F R < p → (M < p ∧ AuxNs133 v.V.toSubring E ∧ AuxNs133 v.V.toSubring E') ∧ (aux_sym_9261 D.L ℂ).det⁻¹ ∈ v.V ∧
      ∀ σ δ, AuxNs104 v 𝔱 M (ρ.e (σ, 1)) δ → δ ∈ ρ.H v.V p M σ := fun p v hp l => ⟨⟨by omega, fun x y => mv hp (aux_sym_4639 x y) (by omega),
    fun x y => mv hp (h_step_24099 x y) (by omega)⟩, mv hp (aux_sym_4729.AuxNs924.aux_lem_4805 (aux_sym_8744.det_lem_27 (aux_sym_4729.M.complex_lem_243 aux_sym_8744 sd) (by omega))) (by omega), fun σ δ h => by
      simpa using (nb D 𝔱 ρ M R sd aux_sym_4713 aux_sym_8942 p hp (by omega) _ v.lt σ).2 v.lt 1 1 1 δ (Nat.coprime_one_left p) (aux_lem_3587 one_pos) (mul_one 1)
        (.one_left _) (by simpa using h)⟩
  obtain ⟨ν, nu⟩ : ∃ ν : T.G →* aux_sym_5046 D.n ℂ, ∀ g, ν g = aux_decl_38 (o.mat g) := ⟨(Rat.castHom ℂ).mapMatrix.toMonoidHom.comp o.mat, fun _ => rfl⟩
  choose d₀ hk using fun g => (o.inj.2 _).1 ⟨g, rfl⟩
  have aux_sym_3 : ∀ g, o.mat g⁻¹ = (o.mat g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
  have lv : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D.aux_sym_5807 M, o.mat g = aux_sym_3395 γ.1 := fun g => by simpa using is.aux_sym_5807 g
  have ex : ∀ s ∈ aux_sym_5088 '' (D.aux_sym_5807 M : Set (aux_sym_5527 D.n)), ∃ g ∈ m.Γ, ν g = aux_decl_38 s := by
    rintro _ ⟨γ, h, rfl⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, aux_lem_11085 h⟩
    exact ⟨g, (lv g).2 ⟨γ, h, e⟩, (nu g).trans (congrArg aux_decl_38 e)⟩
  have ΓK : ∀ S, m.Γ ≤ K ν S := fun S =>
    have : ∀ g ∈ m.Γ, AuxNs133 S (ν g) := fun g h => by obtain ⟨γ, -, e⟩ := (lv g).1 h; rw [nu, e]; exact aux_lem_15355 _
    fun g h => ⟨this g h, this _ (inv_mem h)⟩
  have op : ∀ S (c : ℕ), 0 < c → m.Γ ⊓ J ν S c ∈ T.Op := fun S c c0 => (o.op _).2 ⟨M * c, mul_pos M0 c0, fun g γ h e => by
    obtain ⟨a, b⟩ := ((aux_lem_8125 D _).1 γ).1 h
    have q := (lv g).2 ⟨γ, Subgroup.subset_closure ⟨a, aux_sym_2902.aux_sym_9260 (dvd_mul_right _ _) b⟩, e⟩
    choose Y z using aux_sym_2902.aux_sym_9260 (dvd_mul_left c M) b
    refine ⟨q, ΓK S q, _, aux_lem_15355 (of Y), ?_⟩
    rw [nu, e, aux_sym_6386, aux_sym_6386, ← sub_eq_iff_eq_add']
    ext x y
    simpa [one_apply] using congrArg (Int.cast : ℤ → ℂ) (z x y)⟩
  have aux_sym_10648 : ∀ S c, c ∈ S → ((m.Γ ⊓ J ν S c).subgroupOf m.Γ).Normal := fun S c h =>
    ⟨fun a b g => ⟨(g * a * g⁻¹).2, aux_mem_lem_250 h (ΓK S g.2) b.2⟩⟩
  have aux_sym_5781 : ∀ {p} {v : aux_sym_360 p} {g}, (aux_sym_9261 D.L ℂ).det⁻¹ ∈ v.V → AuxNs133 v.V.toSubring (aux_decl_38 (o.mat g)) → g ∈ K ν v.V.toSubring :=
    fun k h => ⟨nu _ ▸ h, by rw [nu, aux_sym_3]; exact aux_sym_8819 k (hk _) h⟩
  let Z : Subgroup T.G := ⟨⟨⟨{g | Commute (o.mat g) (aux_sym_3395 ρ.ω)}, fun a b => by simpa using Commute.mul_left a b⟩, by simp⟩,
    fun {g} a => show Commute _ _ from aux_sym_3 g ▸ aux_lem_7938 (hk g) a⟩
  let Y : Subgroup T.G := ⟨⟨⟨{g | ∀ a ∈ 𝔱, o.mat g *ᵥ a = a}, fun a b x h => by rw [map_mul, ← mulVec_mulVec, b x h, a x h]⟩, by simp⟩,
    fun {g} a x h => by conv_lhs => rw [← a x h, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]⟩
  have aux_sym_9569 : ∀ {g} {l : _ → ℂ}, (∀ j, aux_decl_38 (o.mat g) *ᵥ ρ.e j = l j • ρ.e j) → ∀ N j, aux_decl_38 (o.mat (g ^ N)) *ᵥ ρ.e j = l j ^ N • ρ.e j :=
    fun e N j => by rw [← nu, map_pow, nu]; exact eq_of_complex_lem_31 (e j) N
  intro r hr aux_sym_1168 W lw _ aux_sym_2220
  obtain ⟨w, rfl⟩ : ∃ w : aux_sym_360 r, w.V = W := ⟨⟨W, lw⟩, rfl⟩
  have tr : ∀ h, aux_sym_2428 𝔱 h → ∃ δ, AuxNs104 w 𝔱 M h δ :=
    tor D _ 𝔱 M R ⟨sd, one.1, sd.2.2, aux_sym_4713.2.1⟩ M0 aux_sym_2561 r hr (by omega) _ lw lw (aux_sym_4729.M.aux_lem_1314 aux_sym_2220 (by omega))
  obtain ⟨⟨h_step_12556, b, b'⟩, aux_sym_6806, aux_sym_8017⟩ := fr r w hr aux_sym_1168
  have c0 := m.op.2 _ (op w.V.toSubring r hr.pos)
  have c1 : (m.Γ ⊓ J ν w.V.toSubring r).relIndex m.Γ ≤ r ^ (D.n * D.n) := by
    have := Fact.mk hr
    choose γ _ e using fun g : m.Γ => (lv g).1 g.2
    refine (Nat.card_le_card_of_injective (fun q (x : Fin D.n × Fin D.n) => (((γ q.out).1 x.1 x.2 : ℤ) : ZMod r)) fun q q' h =>
      Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 ?_)).trans_eq (by simp)
    choose Y z using fun x y => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun h (x, y))
    have f : ν q'.out = ν q.out + (r : ℂ) • aux_decl_38 (aux_sym_3395 (of Y)) := by
      rw [nu, nu, e, e, aux_sym_6386, aux_sym_6386, aux_sym_6386, ← sub_eq_iff_eq_add']
      ext x y
      simpa using congrArg (Int.cast : ℤ → ℂ) (z x y)
    exact ⟨(q.out⁻¹ * q'.out).2, ΓK _ (q.out⁻¹ * q'.out).2, _, (ΓK _ q.out.2).2.mul (aux_lem_15355 (of Y)), show ν (q.out.1⁻¹ * q'.out.1) = _ by
      rw [map_mul, f, mul_add, ← map_mul, inv_mul_cancel, map_one, mul_smul_comm]⟩
  refine aux_sym_4729.M.of_prime_lem_76 (aux_sym_4729.M.aux_lem_24926 (aux_sym_4729.M.aux_lt_lem_721 (aux_sym_4729.aux_sym_8270 F r))) (fun p v hp pl δ Δ hΔ hδ => ?_) le_rfl
  have := aux_sym_8744.aux_sym_78 (R := r) (show 65536 ≤ r by omega)
  have := aux_sym_8744.mul R n0 n0
  have := aux_sym_8744.pow r (a := r) (c := D.n * D.n)
  have pr : r < p := by omega
  have pc := c1.trans_lt (show _ < p by omega)
  obtain ⟨⟨pM, a, a'⟩, k, h_step_46017⟩ := fr p v hp (by omega)
  have u := fun σ τ => mv (v := v) hp (aux_sym_4729.AuxNs924.aux_lem_4805 (aux_sym_8744.aux_lem_13541 (aux_sym_6198 σ) (aux_sym_6198 τ))) (by omega)
  have sp : ∀ j (A B : aux_sym_5046 D.n ℂ), (∀ s ∈ aux_sym_5088 '' (D.aux_sym_5807 M : Set (aux_sym_5527 D.n)), AuxNs133 v.V.toSubring (A * aux_decl_38 s * B)) →
      AuxNs133 v.V.toSubring (A * aux_decl_38 (ad D.L ℚ (Pi.single j 1)) * B) := fun j A B h x y => by
    obtain ⟨S, c, m, q⟩ := aux_sym_8874 D M R sd aux_sym_8942 aux_sym_1530 j
    rw [q, show aux_decl_38 (∑ γ ∈ S, c γ • aux_sym_5088 γ) = ∑ γ ∈ S, (c γ : ℂ) • aux_decl_38 (aux_sym_5088 γ) from (map_sum (Rat.castHom ℂ).mapMatrix _ _).trans
      (Finset.sum_congr rfl fun γ _ => Matrix.ext fun _ _ => Rat.cast_mul _ _), Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun γ w => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h _ ⟨γ, (m γ w).1, rfl⟩).smul (mv hp (aux_sym_4729.M.aux_lem_24355 (m γ w).2) (by omega)) x y
  have co := (Nat.coprime_primes hr hp).2 pr.ne
  have aux_sym_3979 := (Nat.coprime_of_lt_prime M0.ne' pM hp).symm
  have aux_sym_9080 := fun j => pow_mem (natCast_mem w.V.toSubring r) j
  have aux_sym_9982 : ∀ j, AuxNs34 m (m.Γ ⊓ J ν w.V.toSubring (r ^ j)) ∧ ¬ p ∣ (m.Γ ⊓ J ν w.V.toSubring (r ^ j)).relIndex m.Γ := fun j => by
    have q := op w.V.toSubring _ (pow_pos hr.pos j)
    rw [Nat.cast_pow] at q
    have := aux_sym_10648 _ _ (natCast_mem w.V.toSubring r)
    exact ⟨⟨q, inf_le_left, aux_sym_10648 _ _ (aux_sym_9080 j)⟩, fun d => (hp.dvd_mul.1 (aux_sym_204 hp (aux_sym_10648 _ _ (aux_sym_9080 j)) (m.op.2 _ q) (fun γ h => ⟨pow_mem h _, by
      rw [pow_mul]; exact aux_mem_lem_153 (((m.Γ ⊓ J ν w.V.toSubring r).subgroupOf m.Γ).pow_index_mem ⟨γ, h⟩).2 j⟩) d)).elim
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero c0) pc) fun d => Nat.not_dvd_of_pos_of_lt hr.pos pr (hp.dvd_of_dvd_pow d)⟩
  have h_step_10308 : m.Γ ≤ Δ ⊓ Z := fun g h => by
    obtain ⟨γ, h, e⟩ := (lv g).1 h
    exact ⟨(hΔ g).2 (e ▸ ⟨⟨0, aux_lem_11085 h⟩, aux_sym_1308 ▸ aux_lem_14416 (((aux_lem_8125 D M).1 γ).1 h).2⟩), show Commute _ _ from
      e ▸ (aux_eq_lem_7136 ..).symm.trans ((congrArg aux_sym_3395 (aux_eq_lem_8355 aux_sym_2616 aux_sym_7414 h ρ.aux_sym_5619.2.1)).trans (aux_eq_lem_7136 ..))⟩
  have aux_sym_2926 : ∀ η ∈ Δ ⊓ Z, ∃ j, AuxNs133 w.V.toSubring ((r : ℂ) ^ j • ν η) ∧ AuxNs133 w.V.toSubring ((r : ℂ) ^ j • ν η⁻¹) := fun η h =>
    ((hΔ η).1 h.1).1.imp fun j h => by rw [nu, nu, aux_sym_3, ← Nat.cast_pow]; exact ⟨complex_of_subring_lem h, complex_of_subring_lem (aux_lem_33225 h)⟩
  have h_step_34387 := fun i => h_step_46017 _ _ (hδ i).1
  have aux_sym_4526 := fun i => of_prime_coprime_lem_5 (v := w) hr co.symm (h_step_34387 i).1
  have h_step_8314 := fun i => aux_sym_5781 aux_sym_6806 ((aux_sym_4526 i).le aux_le_lem_4959)
  choose x hx x1 aux_sym_9368 using fun i => complex_eq_lem_653 ρ (h_step_34387 i).1 (hδ i).1.2.1
  have lm : ∀ σ, ∀ η ∈ Δ ⊓ Z, ∀ β, aux_sym_10518 ρ v σ (o.mat β) → aux_sym_10518 ρ v σ (o.mat (η * β)) := fun σ η h β ⟨⟨d, c, e⟩, f, n⟩ => by
    obtain ⟨j, q⟩ := ((hΔ η).1 h.1).1
    have z := aux_sym_5781 k ((of_prime_coprime_lem_5 hp (co.pow_left j) q).le aux_le_lem_4959)
    refine ⟨⟨_, (co.pow_left j).mul_left c, by rw [map_mul, mul_assoc]; exact aux_lem_5129 q e⟩, ?_,
      fun y => n (nu _ ▸ ((mul_mem_cancel_left z).1 (aux_sym_5781 k y)).1)⟩
    rw [map_mul, aux_eq_lem_12289, ← mul_assoc, aux_eq_lem_5048 h.2, mul_assoc, ← nu η]; exact z.1.mul f
  have aux_sym_2211 : ∀ {σ β}, β ∈ ρ.H v.V p M σ → aux_sym_10518 ρ v σ β := fun h => ⟨⟨1, p.coprime_one_left, (one_mul p).symm ▸ h.1⟩, (aux_sym_10874.1 h).2.2.2⟩
  have key : ∀ i β, o.mat β ∈ ρ.H v.V p M (ρ.J (Fin.cast o.can.2 i)) → ∀ η ∈ Δ ⊓ Z, ∀ j, ∃ γ ∈ m.Γ ⊓ J ν w.V.toSubring (r ^ j),
      β * (γ * η) * β⁻¹ ∈ Δ ⊓ Z := fun s β h η g j => by
    obtain ⟨S, AuxStruct245, s1, s2, aux_sym_7098⟩ := aux_sym_4293 ρ k aux_sym_3546 aux_sym_10146 i h_step_10740 a a' u hp (hr.two_le.trans_lt pr).ne' (ρ.J (s.cast o.can.2))
    choose! y hy using fun s (h : ∃ β : T.G, AuxStruct245 (o.mat β) s) => h
    have q := aux_sym_2211 (aux_sym_3 β ▸ aux_mem_lem_2489 k h)
    obtain ⟨γ, c, z⟩ := aux_sym_10015 (P := K ν v.V.toSubring) (𝓗 := {β | aux_sym_10518 ρ v _ (o.mat β)}) hp (fun β h => ⟨fun γ g => lm _ _ (h_step_10308 g) β h,
      by_contra fun n => h.2.2 (aux_lem_11875 k (hk β) fun j => sp j _ _ fun s c => by
        obtain ⟨g, c, e⟩ := ex s c
        rw [← e, ← aux_sym_3, ← nu, ← nu, ← map_mul, ← map_mul]
        exact (not_not.1 fun z => n ⟨g, c, z⟩).1)⟩) (Finset.card_image_le.trans s1) (fun β h =>
      let ⟨s, c, e⟩ := s2 _ h; ⟨_, Finset.mem_image_of_mem y c, aux_sym_5781 k (by rw [map_mul, aux_sym_3]; exact aux_sym_7098 _ _ s (hy s ⟨β, e⟩) e)⟩)
      (fun N n e => (hδ s).2 N ((T.up _ (op v.V.toSubring _ (mul_pos hp.pos hp.pos))).1 N fun γ g => (e γ g.1).2 fun β ⟨⟨d, c, f⟩, _⟩ => by
        simpa using (aux_mem_lem_660 (η := β⁻¹) (g := γ) (one_mem _) (by rw [nu, aux_sym_3]; exact complex_of_prime_coprime_lem hp c (aux_lem_33225 f))
          (by rw [inv_inv, nu]; exact complex_of_prime_coprime_lem hp c f) (by simpa using g.2)).1) n fun γ g g' => by
        have z := (e γ g').1 g _ (aux_sym_2211 (h_step_34387 s))
        obtain ⟨γ', c, f⟩ := (lv γ).1 g'
        have q := aux_lem_4168 aux_sym_2616 aux_sym_7414 c (h_step_34387 s)
        rw [← f, ← map_mul] at q
        obtain ⟨γ', c, f⟩ := aux_lem_24660 hp aux_sym_3979 (j := 1) (j' := 1) ((pow_one p).symm ▸ (h_step_34387 s).1) ((pow_one p).symm ▸ q.1)
          (aux_lem_4045 (h_step_34387 s).2.1 (aux_lem_5075 q.2.1)) (by rw [← aux_sym_3, ← map_mul, ← nu, ← mul_assoc]; exact z.1)
          (by rw [← aux_sym_3, ← map_mul, ← nu]; simpa [mul_assoc] using z.2)
        exact (lv _).2 ⟨γ', c, by rw [mul_assoc, map_mul, f, aux_sym_3, ← mul_assoc, aux_eq_lem_14076 (hk _), one_mul]⟩)
      (aux_sym_9982 j).1.2.2 (aux_sym_9982 j).2 _ q _ (lm _ _ g _ q)
    have g' := mul_mem (h_step_10308 c.1) g
    refine ⟨γ, c, (hΔ _).2 ?_, Z.mul_mem (Z.mul_mem h.2.2.1 g'.2) (Z.inv_mem h.2.2.1)⟩
    rw [map_mul, map_mul, aux_sym_3]
    refine aux_sym_23 (v := v) hp aux_sym_3979 hr h.1 ((hΔ _).1 g'.1) ?_
    rw [← aux_sym_3, ← map_mul, ← map_mul, ← nu]
    simpa only [inv_inv, mul_assoc] using z.1
  refine ⟨Δ ⊓ Z, inf_le_left, K ν w.V.toSubring, fun j => J ν w.V.toSubring (r ^ j), ⟨le_antisymm (fun g h => ?_) (le_inf h_step_10308 (ΓK _)), h_step_8314,
    ⟨antitone_nat_of_succ_le fun j => pow_succ (r : ℂ) j ▸ aux_sym_5265 (natCast_mem _ r), fun j => ⟨fun _ h => h.1, fun _ k _ => aux_mem_lem_250 (aux_sym_9080 j) k⟩⟩,
    fun s η h => ⟨key s _ (h_step_34387 s) η h, (key s _ (aux_sym_3 _ ▸ aux_mem_lem_2489 k (h_step_34387 s)) η h 0).imp fun γ c => ⟨c.1.1, by simpa using c.2⟩⟩,
    fun η h j => let ⟨c, e, e'⟩ := aux_sym_2926 η h; ⟨c + c + j, fun g q => aux_mem_lem_660 (aux_sym_9080 j) e e' (by rwa [← pow_add, ← pow_add])⟩, fun j => ?_,
    fun η h η' h' N aux_sym_3759 => ?_, fun s N aux_sym_3759 => by_contra fun n => ?_⟩, aux_sym_9982⟩
  · obtain ⟨⟨j, q⟩, e⟩ := (hΔ g).1 h.1.1
    obtain ⟨γ, c, f⟩ := aux_lem_24660 hr (Nat.coprime_of_lt_prime M0.ne' h_step_12556 hr).symm (j := 0) (aux_lem_3587 one_pos) q (aux_lem_5075 e)
      (by rw [inv_one, one_mul, ← nu]; exact h.2.1) (by rw [mul_one, ← aux_sym_3, ← nu]; exact h.2.2)
    exact (lv g).2 ⟨γ, c, f.trans (one_mul _)⟩
  · choose N aux_sym_3759 e using fun s => aux_sym_2477 hr (h_step_8314 s) (nu _ ▸ aux_sym_4526 s)
    refine ⟨(∏ s, N s) * r ^ j, mul_pos (Finset.prod_pos fun s _ => aux_sym_3759 s) (pow_pos hr.pos j), fun s => ?_⟩
    obtain ⟨c, f⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ s)
    rw [f, pow_mul, pow_mul]
    exact aux_mem_lem_153 (pow_mem (e s) c) j
  · obtain ⟨c, c1, c2⟩ := aux_sym_2926 η h
    obtain ⟨c', aux_sym_10146, -⟩ := aux_sym_2926 η' h'
    have aux_sym_10624 := fun s j => pow_mem (dq h_step_43461 h_step_4581 (hx s) (of_matrix_lem_245 _) j) N
    choose κ hκ using fun z : _ × _ × _ => aux_sym_10299 hr w (aux_sym_4014.inv_mem (aux_sym_4014.sub_mem (aux_sym_10624 z.1 z.2.1) (aux_sym_10624 z.1 z.2.2)))
    refine ⟨∑ z, κ z + (c' + c), fun γ g s e q j l z => ?_⟩
    have off : ∀ y y', y ≠ y' → (E' * ν s * E) y y' ∈ w.V := fun y y' n => by
      have gen : ∀ {A : aux_sym_5046 D.n ℂ} {l : _ → ℂ}, (∀ j, A *ᵥ ρ.e j = l j • ρ.e j) → l (t y) ≠ l (t y') →
          (E' * ν s * E) y y' = (l (t y) - l (t y'))⁻¹ * (E' * (A * ν s - ν s * A) * E) y y' := fun f n => by
        rw [dg _ _ f, mul_sub, sub_mul, Matrix.sub_apply, aux_decl_224 i, aux_decl_24 i, mul_comm _ (_ ∘ t <| y'), ← sub_mul]
        exact (inv_mul_cancel_left₀ (sub_ne_zero.2 n) _).symm
      by_cases f : (t y).1 = (t y').1
      · obtain ⟨j, f⟩ : ∃ j, x j (t y) ^ N ≠ x j (t y') ^ N := by_contra fun z => of_complex_lem_140 ρ aux_sym_1530 _ _ (fun j => aux_sym_9569 (hx j) (N * 2))
          (fun j => ⟨j.cast o.can.2.symm, fun c => ne_of_complex_lem_16 ρ (hδ _).1 (hx _) (by omega)⟩) (t y).1 fun j c => (pow_mul _ _ _).trans
            (aux_sym_9805 (f := fun c => x j ((t y).1, c) ^ N) (by simp [x1]) (by simp [← mul_pow, aux_sym_9368]) (fun q => n (t.injective (Prod.ext f q)))
              ((not_not.1 (not_exists.1 z j)).trans (by rw [f])) c)
        obtain ⟨-, X, aux_sym_1323, aux_sym_1492⟩ := q j
        obtain ⟨c₀, aux_sym_4257⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := κ) (fun _ _ => zero_le) (Finset.mem_univ (j, t y, t y')))
        have := mul_mem (hκ (j, t y, t y')) ((b'.mul ((aux_sym_1323.mul (((aux_sym_10146.mul (ΓK _ g).1).mul c1).mul (pow_mem (h_step_8314 j) N).1)).smul (aux_sym_9080 c₀))).mul b y y')
        rw [gen (aux_sym_9569 (hx j) N) f, ← nu, ← map_mul, show δ j ^ N * s = δ j ^ N * s * (δ j ^ N)⁻¹ * s⁻¹ * (s * δ j ^ N) by group, map_mul, aux_sym_1492,
          add_mul, one_mul, map_mul, add_sub_cancel_left, e, map_mul, map_mul, aux_sym_4257]
        simp only [smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_eq_mul] at this ⊢
        convert this using 1; ring
      · rw [gen ρ.aux_sym_5619.2.2 (ρ.aux_sym_5619.1.ne f), ← aux_sym_6386, nu, ← aux_eq_lem_12289, ← aux_eq_lem_12289,
          (show Commute (o.mat s) _ from (e ▸ mul_mem (mul_mem h' (h_step_10308 g)) h : s ∈ Δ ⊓ Z).2).eq]
        simp
    obtain ⟨y, hy, -⟩ := complex_eq_lem_653 ρ (hk _) (Y.inv_mem (Y.pow_mem (x := δ j) (hδ j).1.2.1 l))
    refine (mul_mem_cancel_left (inv_mem (pow_mem (h_step_8314 j) l))).1 (aux_sym_5781 aux_sym_6806 (of_complex_lem_473 i hr b b' (c := c + c) (fun y y' n => ?_) fun l' => ?_))
    · rw [map_mul, aux_eq_lem_12289, dg _ _ hy, aux_decl_224 i, ← nu]
      exact mul_mem (dq b b' hy (nu _ ▸ (pow_mem (h_step_8314 j) l).2) _) (off y y' n)
    · have := (c2.mul (pow_mem z l').1).mul c1
      rwa [smul_mul_assoc, smul_mul_smul_comm, ← pow_add, ← map_mul, ← map_mul, conj_pow, mul_assoc, inv_mul_cancel_right,
        inv_mul_cancel_left, map_pow, nu] at this
  set σ := ρ.J (s.cast o.can.2)
  obtain ⟨_, h⟩ := tr _ (aux_lem_7743 ρ σ)
  obtain ⟨τ, rfl⟩ := (o.inj.2 _).2 ⟨_, (aux_sym_8017 _ _ h).1⟩
  have h_step_29793 : τ ∈ Δ ⊓ Z := ⟨(hΔ _).2 ⟨h.1, h.2.2.1⟩, (aux_sym_8017 _ _ h).2.2.1⟩
  obtain ⟨y, hy, -⟩ := complex_eq_lem_653 ρ (hk τ) h.2.1
  have n := fun η h => (not_not.1 fun z => n ⟨η, h, z⟩).1
  have := aux_sym_6943 (aux_sym_4618 D M M0 aux_sym_7414 aux_sym_1530) (A := ν (δ s ^ N)) (h := ρ.e (σ, 1)) (fun z c => by
    obtain ⟨g, c, e⟩ := ex z c
    have q := aux_sym_9628 i hr b b' (g := ν (g⁻¹ * δ s ^ N * g)) ((h_step_4581.mul (nu _ ▸ of_matrix_lem_245 _)).mul h_step_43461) (fun j => eq_of_complex_lem_358 ρ h hy (t j)) fun l =>
      ⟨_, _, n _ (mul_mem (pow_mem h_step_29793 l) (h_step_10308 (inv_mem c))), n _ (mul_mem (inv_mem (pow_mem h_step_29793 l)) (h_step_10308 (inv_mem c))), fun A f => by
        rw [f.trans ((nu _).trans (dg _ _ (aux_sym_9569 hy l))).symm]
        simp only [← map_mul]
        exact ⟨congrArg ν (by group), congrArg ν (by group)⟩⟩
    have q' := (aux_lem_11211 (hk (g⁻¹ * δ s ^ N * g))).aux_eq_lem_13733 (aux_eq_lem_4216 (hk _)) (ρ.e (σ, 1))
    rw [dg _ (fun j => ((if σ = j.1 then 1 - (j.2.1 : ℤ) else 0 : ℤ) : ℂ)) fun j => (ρ.wt σ j).trans (by split_ifs <;> simp), ← nu] at q'
    have q' := aux_injective_lem_139 D.mem (q'.trans ((congrArg (· * aux_decl_38 (o.mat (g⁻¹ * δ s ^ N * g))⁻¹) q.eq).symm.trans (by
      rw [mul_assoc, nu, aux_eq_lem_4216 (hk _), mul_one]
      exact (dg _ (fun j => ((if σ = j.1 then 1 - (j.2.1 : ℤ) else 0 : ℤ) : ℂ)) fun j => (ρ.wt σ j).trans (by split_ifs <;> simp)).symm)))
    rw [← e]
    conv_rhs => rw [← q']
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, mul_assoc g⁻¹, mul_inv_cancel_left]) (ρ.e (σ, 0))
  rw [aux_eq_lem_10312, ρ.wt, mulVec_neg, neg_inj, mulVec_smul, nu, aux_sym_9569 (hx s)] at this
  exact ne_of_complex_lem_16 ρ (hδ s).1 (hx s) aux_sym_3759 zero_ne_one (smul_left_injective ℂ (ρ.e.ne_zero (σ, 0)) (by simpa using this))

end aux_sym_6671.AuxNs693.X
