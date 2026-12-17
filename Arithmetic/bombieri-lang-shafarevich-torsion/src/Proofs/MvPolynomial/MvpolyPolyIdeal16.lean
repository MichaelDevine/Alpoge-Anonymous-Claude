module
public import Proofs.NumberField.NumberFieldMvpolyMatrix23
public import Proofs.MvPolynomial.MvpolyPolySubmodule9
public import Proofs.MvPolynomial.MvpolyLe

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_6953 Fintype AuxNs5683
open scoped Nat

public theorem aux_lem_23707 : auxDef_7816 := by
  classical
  intro h_step_8171 h_step_27210 h_step_8714 G G' h_step_35702 hT aux_sym_10797 g M s T R U h_step_52168 hs hR hU
  obtain ⟨N, F, ι, hN₀, h_step_38299, h_step_21078, hrank, aux_sym_4336, hcard, h_step_40667, ⟨hF⟩, h_step_45031⟩ :=
    aux_sym_10797 g M s T R U h_step_52168 hs hR hU
  obtain ⟨hg2, -⟩ := h_step_52168
  have hg : 0 < g := by omega
  have hN : 0 < N := Nat.pos_of_dvd_of_pos h_step_38299 (Nat.factorial_pos _)
  have hgs : g ≤ s := by have := hs.level; omega
  have hb := AuxNs5683.aux_le_lem_2769 h_step_35702 hgs h_step_38299 h_step_21078 hrank aux_sym_4336 hN₀
  obtain ⟨b, h_step_48490⟩ : ∃ b, b = (F.rank + 1) * (F.aux_sym_4039 + 2 + (g - 1)) := ⟨_, rfl⟩
  have h_step_51704 : b ≤ (g + F.rank) * (F.aux_sym_4039 + 2 + (g - 1)) := by
    rw [h_step_48490]; exact Nat.mul_le_mul_right _ (by omega)
  have hsG : s ≤ G' s := (Nat.le_mul_self s).trans ((Nat.le_add_left _ _).trans ((le_max_right _ _).trans hb.2))
  have hp₁ : max (AuxNs5683.auxDef_13755 G s N F.aux_sym_8494) (max T.N₀ N) ≤ G' s := (le_max_left _ _).trans hb.2
  refine ⟨b, h_step_51704.trans hb.1, h_step_8714 _ g _ b (G' s) ?_⟩
  refine ⟨T.root, T.Φ, T.fld_2856, T.poly_fld_11, T.poly_aeval_fld, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hps : s < p := lt_of_le_of_lt hsG hp
  have hp₀ : AuxNs5683.auxDef_13755 G s N F.aux_sym_8494 < p := lt_of_le_of_lt ((le_max_left _ _).trans hp₁) hp
  have h_step_41745 : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.fld_1744 h
    have := (le_max_left T.N₀ N).trans ((le_max_right (AuxNs5683.auxDef_13755 G s N F.aux_sym_8494) _).trans hp₁)
    omega
  have h_step_13302 : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := (le_max_right T.N₀ N).trans ((le_max_right (AuxNs5683.auxDef_13755 G s N F.aux_sym_8494) _).trans hp₁)
    omega
  refine ⟨fun α => ?_, ?_, fun ω hω => ?_⟩
  · obtain ⟨-, n, a, hn, hΔ⟩ := hU α
    refine ⟨n, fun hpn => ?_, hΔ⟩
    have := (Nat.Prime.dvd_factorial hpp).1 (hpp.dvd_of_dvd_pow (hpn.trans hn))
    omega
  · have := (T.zmod_prime_fld p hpp h_step_41745).map (f := algebraMap (ZMod p) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, h_step_52137, h_step_21499, h_step_51619, h_step_28543⟩ := AuxNs5683.mvpoly_poly_eq_zero_of_card_lem h_step_35702.1 hT T hs hN hN₀ h_step_38299 hF h_step_40667
    hcard p hpp hp₀ (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ω hω
  obtain ⟨𝒜, ⟨h_step_8070⟩, hcov, hreg⟩ := h_step_8171 T.cone.auxDef_10237 (auxDef_9557 g) (mvpolyOptionAevalDef_4 T R U).E T.cone.θ g hg F ι
    ((mvpolyOptionAevalDef_4 T R U).aux_sym_2772 rfl (Ideal.Quotient.mk T.cone.I)) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ρ
    ⟨hF.fld_418.symm T.k₁⟩ h_step_45031
  have h_step_23817 := T.fibre p hpp h_step_41745 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ω hω
  have h_step_35146 : ((N : ℕ) : aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact h_step_13302
  let h_step_9880 : T.cone.MvpolyIdealRingHomStruct (T.cone.mvpolyIdealDef_42 T.root ω) 𝒜 :=
    { toBase := Ideal.Quotient.mk T.cone.I
      mvpoly_alg_hom_fld := π
      aux_sym_2146 := Ideal.Quotient.mk_surjective
      fld_1298 := h_step_52137
      ring_hom_fld_8 := Ideal.mk_ker
      ring_hom_fld := h_step_21499
      fld_2137 := h_step_51619
      aux_sym_3218 := h_step_28543
      index := hF.aux_sym_10482.toEmbedding.trans (Function.Embedding.subtype _)
      aux_sym_7810 := hF.aux_sym_7810
      frame_eq := hF.frame_eq
      aux_sym_3578 := hF.aux_sym_3578
      fld_1176 := by
        intro ψ hψ
        have hW : T.cone.W ψ ∈ T.cone.I := by
          by_contra h
          exact hψ ⟨_, congrArg Subtype.val (hF.aux_sym_10482.apply_symm_apply ⟨ψ, h⟩)⟩
        have : map (Int.castRingHom (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (T.cone.W ψ) ∈ RingHom.ker π := by
          rw [h_step_21499]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hW)
        exact (RingHom.mem_ker).1 this
      covers := by
        intro A _ x α hα
        change IsUnit (x (ρ.red (T.cone.aux_sym_4193 (T.cone.Δ α)))) at hα
        obtain ⟨k', f, E, -, hE, hdvd⟩ := T.fld_2583 α
        let ψ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* A :=
          x.comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have h_step_38414 : F.minor (hF.fld_1430.symm ∘ E) = T.cone.aux_sym_4193 (T.D E) := by
          rw [hF.aux_sym_4906]
          congr 2
          funext i
          simp
        refine hcov A x (hF.fld_418.symm k') (hF.fld_1430.symm ∘ E) ?_ ?_
        · rw [h_step_38414, hF.den_eq, Equiv.apply_symm_apply]
          change IsUnit (ψ (C (N : ℤ) * T.ch k' * T.D E))
          rw [mul_assoc, map_mul]
          refine IsUnit.mul ?_ (isUnit_of_dvd_unit (map_dvd ψ (dvd_trans (dvd_mul_right _ _) hdvd)) hα)
          have hC : ψ (C (N : ℤ)) = (x.comp (algebraMap (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ρ.Red)) (N : aux_sym_4249.aux_sym_1256.aux_sym_7932 p) := by
            rw [map_natCast C N]
            simp only [map_natCast]
          rw [hC]
          exact (Ne.isUnit h_step_35146).map _
        · rw [h_step_38414, h_step_51619]
          intro h
          exact h_step_23817.2.2.2.1 E hE (by rw [← h_step_21499]; exact h)
      regular := by
        intro x α hα
        obtain ⟨k', f, E, hf, -, hdvd⟩ := T.fld_2583 α
        let ψ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* aux_sym_4249.aux_sym_1256.aux_sym_7932 p :=
          (x : (F.aux_sym_4228 ρ).Red →+* aux_sym_4249.aux_sym_1256.aux_sym_7932 p).comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hΔ : ψ (T.cone.Δ α) ≠ 0 := hα
        refine ⟨hreg _ _ (hF.fld_418.symm k') ?_, hF.aux_sym_10482.symm ⟨f, hf⟩, ?_⟩
        · rw [hF.den_eq, Equiv.apply_symm_apply]
          change ψ (C (N : ℤ) * T.ch k') ≠ 0
          rw [map_mul]
          refine mul_ne_zero ?_ (ne_zero_of_dvd_ne_zero hΔ
            (map_dvd ψ (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd)))
          rw [map_natCast C N, map_natCast]
          exact h_step_35146
        · rw [show (F.aux_sym_4228 ρ).jacobian = F.jacobian from rfl, hF.aux_sym_3578, Equiv.apply_symm_apply]
          exact ne_zero_of_dvd_ne_zero hΔ (map_dvd ψ (dvd_trans (dvd_mul_left _ _) hdvd)) }
  have hp2 : p ≠ 2 := by omega
  have h_step_8698 : (F.aux_sym_4228 ρ).rank * (F.aux_sym_4228 ρ).fld_139 + ((F.aux_sym_4228 ρ).rank + 1) * (F.aux_sym_4228 ρ).aux_sym_4039 =
      (b : ℤ) := by
    simp only [AuxNs4083.aux_sym_4228, hF.fld_1618, hF.fld_1669, h_step_48490]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring
  obtain ⟨ℒ, P₀, P, hcol⟩ := h_step_27210 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) _ _ (F.aux_sym_4228 ρ) 𝒜 _ b hp2 h_step_8070 h_step_8698
  refine ⟨F.aux_sym_4228 ρ, 𝒜, h_step_9880, rfl, ℒ, P₀, P, ?_, hcol⟩
  change F.fld_1684 = T.cone.k₁
  rw [hF.fld_495, T.k₁_eq]

end aux_sym_5167.aux_sym_6953.AuxNs6656
