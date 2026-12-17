module
public import Proofs.MvPolynomial.MvpolyPolySubmodule9
public import Proofs.WittVector.WittMvpolyPoly13
public import Proofs.MvPolynomial.MvpolyPolyIdealExists
public import Proofs.Localization.LocalizationAlgHom2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.aux_sym_6953 Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

theorem of_card_lem_70 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : auxDef_3832 G) {s : ℕ} (T : AuxNs4691 g M)
    (hs : AuxNs2363 T s) (hg : 0 < g) {N : ℕ}
    (hN : 0 < N) (hN₀ : T.N₀ ∣ N) (h_step_38299 : N ∣ (G s)!) {F : AuxNs4083 T.cone.auxDef_10237 (auxDef_9557 g) g}
    (hF : T.aux_decl_738 N F) (h_step_40667 : ∀ a, ∃ c, F.coord a = algHomDef_256 M c) (hcard : card F.fld_219 ≤ s) :
    T.cone.mvpolyPolyPrimeDef_7 g (g * auxDef_4242 g - 2) ((g + F.rank) * (F.aux_sym_4039 + 2 + (g - 1)))
      (max (auxDef_13755 G s N F.aux_sym_8494) (max T.N₀ N)) := by
  classical
  have h_step_23599 := mvpoly_poly_eq_zero_of_card_lem hG hT T hs hN hN₀ h_step_38299 hF h_step_40667 hcard
  refine ⟨T.root, T.Φ, T.fld_2856, T.poly_fld_11, T.poly_aeval_fld, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hp₀ : auxDef_13755 G s N F.aux_sym_8494 < p := lt_of_le_of_lt (le_max_left _ _) hp
  have h_step_41745 : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.fld_1744 h
    have := le_max_left T.N₀ N
    have := le_max_right (auxDef_13755 G s N F.aux_sym_8494) (max T.N₀ N)
    omega
  have h_step_13302 : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := le_max_right T.N₀ N
    have := le_max_right (auxDef_13755 G s N F.aux_sym_8494) (max T.N₀ N)
    omega
  refine ⟨?_, fun ω hω => ?_⟩
  · have := (T.zmod_prime_fld p hpp h_step_41745).map (f := algebraMap (ZMod p) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, h_step_52137, h_step_21499, h_step_51619, h_step_28543⟩ := h_step_23599 p hpp hp₀ (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ω hω
  obtain ⟨𝒜, hcov, hreg⟩ :=
    AuxNs1443.aux_lem_18953 T.cone.auxDef_10237 (auxDef_9557 g) g hg F _ ρ ⟨hF.fld_418.symm T.k₁⟩
  have h_step_23817 := T.fibre p hpp h_step_41745 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ω hω
  have h_step_35146 : ((N : ℕ) : aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact h_step_13302
  refine ⟨F.aux_sym_4228 ρ, 𝒜, ⟨?_⟩, rfl, ?_⟩
  · exact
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
  · have hd : 2 ≤ auxDef_4242 g := by unfold auxDef_4242; omega
    have hgd : 2 ≤ g * auxDef_4242 g := le_trans hd (Nat.le_mul_of_pos_left _ hg)
    simp only [AuxNs60.AuxNs1802.aux_sym_257, AuxNs4083.aux_sym_4228, hF.fld_1618, hF.fld_1669,
      hF.fld_495]
    push_cast [Nat.cast_sub hgd, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring

end aux_sym_5167.aux_sym_6953.AuxNs5683
