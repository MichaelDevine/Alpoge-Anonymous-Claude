import Proofs.Matrix.MatrixSubgroupDefs
import Proofs.Complex.SubgroupPrimeCoprimeLe
import Proofs.Matrix.MatrixIdealRingHom11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs693.AuxNs1340
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000 aux_sym_6671.aux_sym_3000.aux_sym_3159
open AuxNs6498 (aux_sym_360 aux_sym_10430 AuxNs104 auxDef_501 auxDef_8790)

variable {D : AuxStruct54} {p M N : ℕ} {v : aux_sym_360 p} {V : ValuationSubring ℂ} {T : aux_sym_6157} {m : T.aux_sym_6412} {𝔱 : aux_sym_5898 D.n}
theorem coprime_of_prime_lem {n : ℕ} (hp : p.Prime) (h : N ∈ auxDef_501 n p) : N.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h.2 p hp k (Dvd.intro _ rfl)).symm
theorem of_complex_lem_799 {ι : Type} (b : Module.Basis ι ℂ (aux_sym_3583 D.n ℂ)) {h} (a : h ∈ aux_sym_13 𝔱) (k : ∀ i, ∃ l : ℤ, ad D.L ℂ h *ᵥ b i = (l : ℂ) • b i) :
    aux_sym_2428 𝔱 h := ⟨Submodule.span_mono (by rintro _ ⟨x, r, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, r, rfl⟩, rfl⟩) a, fun x l x0 q => by
  classical
  choose χ k using k
  obtain ⟨i, n⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 x0)
  have := LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ (ad D.L ℂ h).mulVecLin) (f₂ := (χ i : ℂ) • b.coord i) fun s => by
    by_cases z : s = i <;> simp [k, z]) x
  rw [LinearMap.comp_apply, mulVecLin_apply, q, map_smul] at this
  exact ⟨χ i, mul_right_cancel₀ n this⟩⟩
theorem ring_hom_iff_of_ideal_lem_2 {A : Type} [CommRing A] (I : Ideal A) [I.IsPrime] : ∃ (κ : Type) (_ : Field κ) (r : A →+* κ),
    (∀ a, r a = 0 ↔ a ∈ I) ∧ ∀ b, ∃ a a', b = r a / r a' := by
  refine ⟨FractionRing (A ⧸ I), inferInstance, (algebraMap (A ⧸ I) _).comp (Ideal.Quotient.mk I), fun a =>
    (map_eq_zero_iff (algebraMap (A ⧸ I) _) (IsFractionRing.injective (A ⧸ I) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun b => ?_⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A ⧸ I) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, a', rfl⟩
theorem ring_hom_exists_lem_2 (G : AuxStruct77 m V p) : ∃ (κ : Type) (_ : Field κ) (r : m.A V ⊤ →+* κ), aux_sym_6687 r :=
  let ⟨_, _, _, _, _, h⟩ := G; haveI := h.aux_sym_9431; ring_hom_iff_of_ideal_lem_2 (m.aux_sym_251 V ⊤)
theorem aux_lem_24265 {h δ} (k : M ∣ N) (t : AuxNs104 v 𝔱 N h δ) : AuxNs104 v 𝔱 M h δ := by
  obtain ⟨c, rfl⟩ := k
  obtain ⟨a, b, ⟨j, A, e⟩, f⟩ := t
  exact ⟨a, b, ⟨j, (c : ℤ) • A, e.trans (Matrix.ext fun i j => by
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc])⟩, f⟩
theorem aux_lem_12906 (K : aux_sym_6424) [f : FiniteDimensional ℚ K] : aux_sym_298 fun p v => AuxNs4126 K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
theorem aux_lem_5485 (D : AuxStruct54) : aux_sym_10430 D D 1 1 := by
  have h : D.Hom D 1 := ⟨fun x => by simp, fun y h => by rwa [Matrix.map_one _ (by simp) (by simp), one_mulVec]⟩
  exact ⟨one_pos, h, 1, h, mul_one _, mul_one _, fun i j => by constructor <;> (rw [one_apply]; split_ifs <;> simp)⟩

theorem aux_sym_5037 (aux_sym_10046 : aux_sym_8862) (nb : aux_sym_4453) (ta : auxDef_10400) (div : auxDef_9282) (tor : auxDef_11570) (gp : auxDef_144) (den : auxDef_4243) (aux_sym_5387 : coprimeDef_26) (aux_sym_2103 : complexDef_243)
    (aux_sym_939 : aux_sym_3000.aux_sym_7922.auxDef_3080) : AuxNs5946 := by
  intro D 𝔱 ρ C M T o m on M0 aux_sym_7414 is
  obtain ⟨K, d, x, _, d0, aux_sym_3843, aux_sym_6612, h⟩ := aux_sym_10046 D 𝔱 ρ C M T o m on M0 aux_sym_7414 is
  have r' : m.AuxNs243 aux_sym_4014 x := fun i => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨_, aux_sym_6612 i⟩ : K)).algHom K.val)
  obtain ⟨_, -, ta⟩ := ta D 𝔱 ρ C M T o m on M0 aux_sym_7414 is x aux_sym_3843
  refine of_prime_lem_42 (gp D 𝔱 ρ C M T o m on M0 aux_sym_7414 is) fun r _ hr gp => of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (aux_lem_12906 K)
    (tor D _ 𝔱 (M * d) on.1 (Nat.mul_pos M0 d0))) (aux_lem_18178 (aux_mem_lem_733 D.n hr.pos) (aux_lem_18178 (aux_lem_18178 (aux_lem_18178 (aux_lem_13102 h)
      (aux_lem_13102 (nb D 𝔱 ρ M M0 aux_sym_7414 on.2.1))) (aux_lem_27277 gp)) (aux_lem_18178 (aux_lem_27277 (aux_sym_5387 D C M T o m M0 aux_sym_7414 is)) (aux_lem_27277 (aux_sym_2103 D C M T o m M0 aux_sym_7414 is).2))))) ?_
  rintro p v hp ⟨⟨sp, tr⟩, al, ⟨⟨⟨G, cp, pt, n1, h⟩, nb⟩, gp⟩, aux_sym_4428, -, aux_sym_1028, -⟩ Δ y aux_sym_8744 aux_sym_10818 aux_sym_2431
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (of_complex_lem_799 ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r₀, R⟩ := ring_hom_exists_lem_2 G
  obtain ⟨s, Φ, φ, f, -⟩ := h sp v.lt κ r₀ δ R h'
  have aux_sym_9982 : ∀ j, aux_sym_9982 m m (δ j)⁻¹ ≤ p + 1 := fun j => (aux_sym_9214.aux_sym_175 hp (n1 (ρ.J (j.cast o.can.2)))).1 _ (by
    simpa only [Set.mem_preimage, one_mul, mul_one] using (nb _).2 v.lt 1 1 1 _ p.coprime_one_left (aux_lem_5485 D) (mul_one _)
      (Commute.one_left _) (aux_lem_24265 (by simp) (h' j)))
  have cr : ∀ j, aux_sym_2857 m m v.V p (s j) (δ j) (Φ j) := fun j => by
    obtain ⟨t, l, l1, aux_sym_1247, aux_sym_2187, -⟩ := ta (δ j) (h' j).2.1
    obtain ⟨i, z⟩ := aux_sym_1398 m (δ j • x)
    have q := aux_sym_4673 (m := m) t (δ j • x) i
    have q' := aux_sym_4673 (m := m) (s j) (δ j • x) i
    rw [aux_sym_2187] at q
    rw [(f.fix.2 j).1, q] at q'
    have lv : ∀ i, v.V.valuation (l (ρ.J i)) = if i = j.cast o.can.2 then v.V.valuation p else 1 := fun i => by
      have := (h' j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
        rw [ρ.wt]; simp [eq_comm]) (l1 _)
      split_ifs at this ⊢ <;> simpa using this
    refine ⟨⟨o.can.1, G, G, cp⟩, ⟨(f.pf j).pb, ?_⟩, aux_sym_9982 j⟩
    rw [← mul_right_cancel₀ z q']
    refine ⟨?_, by simpa [lv] using congrArg v.V.valuation aux_sym_1247⟩
    rw [eq_div_of_mul_eq z q.symm, ← inv_inv (δ j), ← aux_eq_lem_303]
    exact div_mem (r' _) (aux_sym_138 r' _)
  obtain ⟨Δ', le, 𝒦, 𝒥, g, l⟩ := gp δ Δ aux_sym_8744 fun j => ⟨aux_lem_24265 (dvd_mul_right M d) (h' j),
    div T m m v.V p _ _ _ x (cr j) ⟨pt, (f.fix.2 j).1.symm ▸ pt⟩⟩
  have aux_sym_9054 := den T m m v.V p κ κ r₀ r₀ G G R R cp x s δ Φ φ Δ' 𝒦 𝒥 f r' (fun η a => by
    obtain ⟨j, k⟩ := ((aux_sym_8744 η).1 (le a)).1
    refine aux_sym_4428 (fun _ α c k ⟨_, i⟩ => ?_) _ (coprime_of_prime_lem hp (al j)) (.inl (al j)) η k η (Subgroup.mem_zpowers η)
    obtain ⟨x', e⟩ : AuxNs6498.aux_sym_79 α c ∈ Set.range o.pr := o.im.1.ge (k.2.1.2 c i.1)
    exact e ▸ (aux_sym_1028 x').2 (aux_sym_1588 cp x')) g aux_sym_9982 fun j => ⟨(l j).1, aux_sym_939 T m v.V p G _ (l j).1 (l j).2⟩
  obtain ⟨t, rfl⟩ := (o.im.2 x y).1 (aux_sym_3843.trans aux_sym_10818.symm)
  refine fun a va => aux_sym_9054 a fun η k u u1 => ?_
  have := va η (le k) (u * t⁻¹) (by simp [u1, aux_lem_21797 pt aux_sym_2431])
  rwa [T.aux_sym_1126, mul_smul, inv_smul_smul] at this

end aux_sym_6671.AuxNs693.AuxNs1340
