module
public import Proofs.Galois.GaloisIntermediateFieldNumberField35

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core MvPolynomial IntermediateField

namespace IntermediateFieldMvpolyNs3

def auxDef_9015 (b : ℕ) : ℕ := b.factorial * (3 * (b * (b.factorial * 2)))

def auxDef_5330 (b : ℕ) : ℕ :=
  2 * (b + (auxDef_9015 b + (auxDef_9015 b + (b * 2 + (b * b + (1 + (auxDef_9015 b + 1) ^ b * 3))))))

def auxDef_8440 (G : ℕ → ℕ) (b : ℕ) : ℕ := b + G b

theorem card_le_lem_180 {d b : ℕ} (h : d ≤ b) : Fintype.card (AuxNs323 d) ≤ auxDef_9015 b := by
  have inj : Function.Injective fun a : AuxNs323 d => (a.perm, a.coord, a.start, a.aux_sym_2922, a.shift) := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    rfl
  refine (Fintype.card_le_of_injective _ inj).trans ?_
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_bool, auxDef_9015]
  have hf := Nat.factorial_le h
  gcongr

theorem card_le_of_finset_lem_17 {d s b : ℕ} (hd : d ≤ b) (hs : s ≤ b) (S : Finset (Frame d s)) :
    Fintype.card (finsetDef_344 d s S) ≤ auxDef_5330 b := by
  have hc := card_le_lem_180 hd
  have hS : Fintype.card S ≤ (auxDef_9015 b + 1) ^ b := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_univ S).trans ?_
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ hc) s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, auxDef_5330]
  gcongr

theorem aux_lem_16190 (hH : auxDef_4380) {X a b s : ℕ} {K : intermediateFieldDef_17 s} {f : K} (hX : 2 ≤ X) (h : aux_sym_907 X a f)
    (hab : a ≤ b) : aux_sym_907 X b f := by
  obtain ⟨y, z, hy, hz, aux_sym_4960, sz, h_step_18726, e⟩ := h
  exact ⟨y, z, hy, hz, (hH s X a b y y hX).1 aux_sym_4960 hab, (hH s X a b z z hX).1 sz hab, h_step_18726, e⟩

theorem aeval_eq_of_mvpoly_ring_hom_lem_15 {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S] (f : R →+* S) (v : ι → R)
    (P : MvPolynomial ι ℤ) : f (aeval v P) = aeval (fun i => f (v i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ R), eq_intCast (algebraMap ℤ S), map_intCast]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP => rw [map_mul, map_mul, map_mul, hP, aeval_X, aeval_X]

theorem eq_of_complex_lem_539 {X b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (𝔽 : AuxNs4659 X b s d t c) :
    𝔽.aux_sym_6651 ^ d.factorial = 1 := by
  apply Subtype.ext
  have e := congrArg (fun y : auxDef_9537 s => (y : auxDef_5737 s)) 𝔽.hζ.2.1
  simpa [AuxNs4659.aux_sym_6651] using e

theorem mvpoly_aeval_eq_of_complex_lem_13 {X b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (𝔽 : AuxNs4659 X b s d t c)
    (j : Fin s) : ∃ P : MvPolynomial (Fin d) ℤ, aeval 𝔽.conj P = mvpolyAlgHomDef_19 (auxDef_13582 𝔽.Θ) j := by
  obtain ⟨P, hP⟩ := 𝔽.coords j
  refine ⟨P, (algebraMap (auxDef_13582 𝔽.Θ) (auxDef_5737 s)).injective ?_⟩
  have hc : (fun i => algebraMap (auxDef_13582 𝔽.Θ) (auxDef_5737 s) (𝔽.conj i)) =
      fun i => (𝔽.y i : auxDef_5737 s) / 𝔽.g₀ := by
    funext i
    rw [AuxNs4659.conj, map_div₀, map_intCast]
    rfl
  rw [aeval_eq_of_mvpoly_ring_hom_lem_15, hc, hP, mvpolyAlgHomDef_19, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rfl

end IntermediateFieldMvpolyNs3
open IntermediateFieldMvpolyNs3

def auxDef_8008 (G : ℕ → ℕ) (b : ℕ) : ℕ :=
  auxDef_8440 G (auxDef_8440 G (auxDef_8440 G (auxDef_8440 G (auxDef_8440 G b))) + auxDef_5330 b) + (G b + b).factorial

theorem aux_lem_24936 {G G' : ℕ → ℕ} (hH : auxDef_4380) (hS : mvpolyAevalDef_75) (hF : numberFieldFinrankDef_95 G)
    (hD : auxDef_5310) (hT : AuxNs4274 G) (hR : polyCardDef_4 G) (hV : complexDef_369 G) (hA : complexFinsetDef_11 G) (hM : finsetDef_411)
    (hP : AuxNs1008) (hQ : mvpolyMatrixDetDef_13) (hG : ∀ b, auxDef_8008 G b ≤ G' b) : galoisNumberFieldMatrixDef G' := by
  intro X b s r d F _ _ x₀ S₀ hd hsr h0 h1 hX hdb hs
  have aux_sym_8090 : s ≤ b := by omega
  have σ : Fin d ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq ((AlgHom.card ℚ F ℂ).trans hd)).symm
  obtain ⟨𝔽⟩ := hF X b s r d F x₀ S₀ σ hd hsr (by omega) hX hdb
  haveI : FiniteDimensional (localizationDef_13 s) (auxDef_13582 𝔽.Θ) :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨𝒟⟩ := hD s (auxDef_13582 𝔽.Θ)
  have hn := hG b
  rw [auxDef_8008] at hn
  generalize e₁ : auxDef_8440 G b = b₁ at hn
  generalize e₂ : auxDef_8440 G b₁ = b₂ at hn
  generalize e₃ : auxDef_8440 G b₂ = b₃ at hn
  generalize e₄ : auxDef_8440 G b₃ + auxDef_5330 b = b₄ at hn
  rw [auxDef_8440] at e₁ e₂ e₃ e₄ hn
  have house : ∀ n, G b ≤ n → AuxNs211 X n 𝔽.Θ := fun n h => (hH s X (G b) n 𝔽.Θ 𝔽.Θ hX).1 𝔽.hΘ.1 h
  have values := hV X (G b) b₁ s d _ _ 𝔽 hX (by omega) (by omega) (by omega)
  obtain ⟨S, root, par, pos, P, aux_sym_5102, aux_sym_6395, h_step_5968, h_step_27684⟩ := hT X b₂ s (AuxNs323 d) 𝔽.Θ 𝒟
    (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) hX hs (by omega) (house _ (by omega)) (𝔽.hΘ.2.trans (by omega))
    fun a => aux_lem_16190 hH hX (values a).1 (by omega)
  let 𝒯 : AuxNs2436 𝒟 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) X (G b₂) S := ⟨root, par, pos, P, aux_sym_5102, aux_sym_6395, h_step_5968, h_step_27684⟩
  have family := hA X (G b) (G b₂) b₃ s d _ _ 𝔽 𝒟 S 𝒯 hX (by omega) (by omega) (by omega) (by omega)
    fun i => ⟨fun e => h0 ((σ i).toRingHom.injective (e.trans (map_zero _).symm)),
      fun e => h1 ((σ i).toRingHom.injective (e.trans (map_one _).symm))⟩
  obtain ⟨R⟩ := hR X b₄ s (finsetDef_344 d s S) 𝔽.Θ 𝒯.aux_sym_104 hX (by omega)
    ((card_le_of_finset_lem_17 hdb aux_sym_8090 S).trans (by omega)) (house _ (by omega)) (𝔽.hΘ.2.trans (by omega))
    fun φ => aux_lem_16190 hH hX (family φ).2 (by omega)
  by_cases hδ : aeval S₀.aux_sym_313 R.δ = 0
  · exact .inl ⟨R.δ, R.ne.1, (hS _ X (G b₄) (G' b) R.δ R.δ hX).1 R.small.2.1 (by omega), hδ⟩
  obtain ⟨𝓜, small, aux_sym_8590, aux_sym_1070⟩ := hM X (G b₂) (G b₄) (G' b) s d 𝔽.Θ 𝒟 𝔽.aux_sym_6651 𝔽.conj S 𝒯 R hX (by omega)
    (by omega) fun φ => (family φ).1
  have hfac : (G b + d).factorial ≤ (G b + b).factorial := Nat.factorial_le (by omega)
  obtain ⟨L, _, _, _, σ', ϑ, Γ, point, func, mem, hconj, hprim⟩ := hP X (G b) (G b₄) (G' b) s d F x₀ σ S₀.aux_sym_313 𝔽 S
    𝒯.aux_sym_104 R 𝓜 hd (by omega) aux_sym_1070 aux_sym_8590 hδ (fun _ => rfl) rfl
  obtain ⟨g, A, gen, minor, frames⟩ := hQ X (G b₂) s d (auxDef_13582 𝔽.Θ) 𝒟 𝔽.aux_sym_6651 𝔽.conj S 𝒯 L Γ
    (𝓜.val Empty.elim S₀.aux_sym_313 ϑ) func (fun φ => ⟨(family φ).1, mem φ⟩) (eq_of_complex_lem_539 𝔽) hprim (mvpoly_aeval_eq_of_complex_lem_13 𝔽)
  rw [show (fun i => 𝓜.val Empty.elim S₀.aux_sym_313 ϑ (auxDef_2158 i)) = fun i => σ' i x₀ from funext hconj] at gen frames
  refine .inr ⟨L, inferInstance, inferInstance, inferInstance, σ', _, ϑ, g, A, S, 𝓜, small, point, gen, minor,
    fun H aux_sym_8036 => ?_⟩
  obtain ⟨β, π, hfr, hph⟩ := frames H aux_sym_8036
  refine ⟨β, π, fun a => ?_, ?_⟩
  · rw [congrFun (congrFun aux_sym_1070.index.1 β) a]
    exact hfr a
  · rw [congrFun aux_sym_1070.index.2 β]
    exact hph

theorem aux_lem_30753 : auxDef_6379 := fun G _ hH hS hF hD hT hR hV hA hM hP hQ =>
  ⟨auxDef_8008 G, fun _ _ hG => aux_lem_24936 hH hS hF hD hT hR hV hA hM hP hQ hG⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472
