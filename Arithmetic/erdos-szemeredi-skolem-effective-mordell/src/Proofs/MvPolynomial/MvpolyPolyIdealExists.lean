module
public import Proofs.MvPolynomial.MvpolyPolySubmodule16
public import Proofs.WittVector.WittMvpolyPolyDefs2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_5167.AuxStruct51 aux_sym_5167.AuxNs256 TensorProduct

variable {g M : ℕ}

namespace AuxNs4691

variable (T : AuxNs4691 g M)

theorem aux_exists_lem_193 (hA : ringHomDef_5) (hS : AuxNs41.mvpolyIdealLocalizationDef_6) (hg : 0 < g) (hM : 0 < M)
    (h2 : 2 ∣ M) (ht : cardDef_86 g M) :
    ∃ b : ℕ, T.cone.mvpolyPolyPrimeDef g (g * auxDef_4242 g - 2) b := by
  obtain ⟨N, F, hN, hN₀, ⟨hF⟩⟩ := T.aux_lt_lem_335 hS hM h2 ht
  obtain ⟨p₀, h_step_23599⟩ := T.aux_lem_27838 hN hN₀ hF
  refine ⟨(g + F.rank) * (F.aux_sym_4039 + 2 + (g - 1)), T.root, T.Φ, max p₀ (max T.N₀ N),
    T.fld_2856, T.poly_fld_11, T.poly_aeval_fld, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hp₀ : p₀ < p := lt_of_le_of_lt (le_max_left _ _) hp
  have h_step_41745 : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.fld_1744 h
    have := le_max_left T.N₀ N
    have := le_max_right p₀ (max T.N₀ N)
    omega
  have h_step_13302 : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := le_max_right T.N₀ N
    have := le_max_right p₀ (max T.N₀ N)
    omega
  refine ⟨?_, fun ω hω => ?_⟩
  · have := (T.zmod_prime_fld p hpp h_step_41745).map (f := algebraMap (ZMod p) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, h_step_52137, h_step_21499, h_step_51619, h_step_28543⟩ := h_step_23599 p hpp hp₀ (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ω hω
  obtain ⟨𝒜, hcov, hreg⟩ := hA T.cone.auxDef_10237 (auxDef_9557 g) g hg F _ ρ ⟨hF.fld_418.symm T.k₁⟩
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
        intro φ hφ
        have hW : T.cone.W φ ∈ T.cone.I := by
          by_contra h
          exact hφ ⟨_, congrArg Subtype.val (hF.aux_sym_10482.apply_symm_apply ⟨φ, h⟩)⟩
        have : map (Int.castRingHom (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (T.cone.W φ) ∈ RingHom.ker π := by
          rw [h_step_21499]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hW)
        exact (RingHom.mem_ker).1 this
      covers := by
        intro A _ x α hα
        change IsUnit (x (ρ.red (T.cone.aux_sym_4193 (T.cone.Δ α)))) at hα
        obtain ⟨k', f, E, -, hE, hdvd⟩ := T.fld_2583 α
        let φ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* A :=
          x.comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have h_step_38414 : F.minor (hF.fld_1430.symm ∘ E) = T.cone.aux_sym_4193 (T.D E) := by
          rw [hF.aux_sym_4906]
          congr 2
          funext i
          simp
        refine hcov A x (hF.fld_418.symm k') (hF.fld_1430.symm ∘ E) ?_ ?_
        · rw [h_step_38414, hF.den_eq, Equiv.apply_symm_apply]
          change IsUnit (φ (C (N : ℤ) * T.ch k' * T.D E))
          rw [mul_assoc, map_mul]
          refine IsUnit.mul ?_ (isUnit_of_dvd_unit (map_dvd φ (dvd_trans (dvd_mul_right _ _) hdvd)) hα)
          have hC : φ (C (N : ℤ)) = (x.comp (algebraMap (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ρ.Red)) (N : aux_sym_4249.aux_sym_1256.aux_sym_7932 p) := by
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
        let φ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* aux_sym_4249.aux_sym_1256.aux_sym_7932 p :=
          (x : (F.aux_sym_4228 ρ).Red →+* aux_sym_4249.aux_sym_1256.aux_sym_7932 p).comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hΔ : φ (T.cone.Δ α) ≠ 0 := hα
        refine ⟨hreg _ _ (hF.fld_418.symm k') ?_, hF.aux_sym_10482.symm ⟨f, hf⟩, ?_⟩
        · rw [hF.den_eq, Equiv.apply_symm_apply]
          change φ (C (N : ℤ) * T.ch k') ≠ 0
          rw [map_mul]
          refine mul_ne_zero ?_ (ne_zero_of_dvd_ne_zero hΔ
            (map_dvd φ (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd)))
          rw [map_natCast C N, map_natCast]
          exact h_step_35146
        · rw [show (F.aux_sym_4228 ρ).jacobian = F.jacobian from rfl, hF.aux_sym_3578, Equiv.apply_symm_apply]
          exact ne_zero_of_dvd_ne_zero hΔ (map_dvd φ (dvd_trans (dvd_mul_left _ _) hdvd)) }
  · have hd : 2 ≤ auxDef_4242 g := by unfold auxDef_4242; omega
    have hgd : 2 ≤ g * auxDef_4242 g := le_trans hd (Nat.le_mul_of_pos_left _ hg)
    simp only [AuxNs60.AuxNs1802.aux_sym_257, AuxNs4083.aux_sym_4228, hF.fld_1618, hF.fld_1669,
      hF.fld_495]
    push_cast [Nat.cast_sub hgd, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring

end AuxNs4691

theorem aux_le_lem_300 (hC : auxDef_13360) (hF : auxDef_8410) (hA : ringHomDef_5)
    (hS : AuxNs41.mvpolyIdealLocalizationDef_6) : ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∃ (𝒞 : Cone) (b : ℕ), 𝒞.AuxNs431 g M ∧ 𝒞.mvpolyPolyPrimeDef g (g * auxDef_4242 g - 2) b := by
  intro g hg
  obtain ⟨M₁, hM₁⟩ := hC g hg
  obtain ⟨M₂, hM₂⟩ := hF g
  refine ⟨4 * (M₁ + M₂ + 1), by positivity, fun M hM hdvd => ?_⟩
  have hle : 4 * (M₁ + M₂ + 1) ≤ M := Nat.le_of_dvd hM hdvd
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hdvd
  obtain ⟨T⟩ := hM₁ M hM (by omega) h4
  have ht := (hM₂ M hM (by omega) h4).2.1
  obtain ⟨b, hb⟩ := T.aux_exists_lem_193 hA hS (by omega) hM (dvd_trans (by norm_num) h4) ht
  exact ⟨T.cone, b, T.aux_lem_261, hb⟩

end aux_sym_5167.aux_sym_6953
