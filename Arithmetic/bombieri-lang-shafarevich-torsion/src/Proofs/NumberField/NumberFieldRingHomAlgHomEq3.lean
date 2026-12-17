module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1241
open aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4104

theorem coeff_eq_of_ring_hom_complex_lem {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra aux_sym_7787 F]
    {a : L →+* aux_sym_7787} {ψ : K →+* F} {g : ℕ} (hL : AuxNs2346) (hB : AuxNs1853) (hψ : AuxNs3603 a ψ)
    (m : AuxNs1953 L K g) (σ : aux_sym_7787 →+* ℂ) :
    m.integralRingHomAlgHomDef (σ.comp a) = ringHomComplexEnnrealDef σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have aux_sym_8036 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis aux_sym_8036 σ).symm

theorem aux_lem_30748 {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra aux_sym_7787 F]
    {a : L →+* aux_sym_7787} {ψ : K →+* F} {g : ℕ} (hL : AuxNs2346) (hB : AuxNs1853) (hψ : AuxNs3603 a ψ)
    (m : AuxNs1953 L K g) (hm : m.AuxNs315) : AuxNs19 (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have aux_sym_8036 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr aux_sym_8036, fun σ => ?_⟩
  rw [← coeff_eq_of_ring_hom_complex_lem hL hB hψ m σ]
  exact hm _

theorem aux_sym_4392 (k : AuxStruct341) (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K)
    (m : AuxNs1953 K A.auxDef_212 A.dim) (hm : m.AuxNs315) (hg : A.dim ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra aux_sym_7787 F) (ψ : A.auxDef_212 →+* F),
      AuxNs3603 (algebraMap K aux_sym_7787) ψ ∧ AuxNs769 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
      AuxNs19 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ ringHomAlgHomDef_2 A (algebraMap K aux_sym_7787) ψ A.dim := by
  have K₀ := k.toAuxStruct299
  obtain ⟨R, C, aux_sym_5944⟩ := k.aux_sym_11008
  have hg' : 0 < A.dim := Nat.pos_of_ne_zero hg
  obtain ⟨_, τ, n, u, W, T, hn, hτ, -, hu, -⟩ := aux_sym_5944 0 K A
  obtain ⟨M₀, h_step_23216, hω⟩ := K₀.aux_sym_4133
  have hM : 0 < 2 * n * M₀ A.dim := by have := h_step_23216 A.dim; positivity
  have aux_sym_8077 : Even (2 * n * M₀ A.dim) := (even_two.mul_right n).mul_right _
  obtain ⟨E, _, _, x, hx⟩ := K₀.aux_sym_7397 _ _ hM τ aux_sym_8077 hτ
  obtain ⟨φ₀, x₀, sp⟩ := hω _ _ hM τ aux_sym_8077 hτ E x hx hg' (dvd_mul_left _ _)
  obtain ⟨F, _, _, ψ, j, b⟩ := k.between _ _ hM τ aux_sym_8077 hτ E x hx K A _ n u hu ((dvd_mul_left n 2).mul_right _)
  obtain ⟨a⟩ := b.back
  have s := K₀.aux_sym_3355 E F a j _ φ₀ x₀ sp
  have r := aux_lem_30748 K₀.aux_sym_6498 K₀.aux_sym_512 b.closure m hm
  obtain ⟨c, hc⟩ := (s.2.2 _ _).1 r
  exact ⟨F, _, _, ψ, b.closure, K₀.aux_sym_3304.1 E F a _ φ₀ x₀ _ _ c sp.2.1 hc, r,
    k.aux_sym_6201 _ _ hM τ aux_sym_8077 hτ E x hx K F A _ u ψ j hg' b⟩

end aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1241
