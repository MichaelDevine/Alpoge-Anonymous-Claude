module
public import Proofs.General.AuxDefs20
public import Proofs.NumberField.NumberFieldFinrankLinIndepExists

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal ENNReal

private def algHomDef_32 : AuxNs395 aux_sym_7787 where
  P _ _ _ := .of PUnit
  map _ := 0
  pt _ := 0
  injective a b _ := AlgHom.ext fun c => (a.commutes c).trans (b.commutes c).symm
  map_pt _ _ := rfl
  add a _ h := ⟨a, rfl, h⟩
  neg := ⟨AlgHom.id _ _, rfl⟩

public theorem aux_lem_20506 : auxDef_2916 := by
  intro K₀ hB hS hP hI ⟨R, C, aux_sym_5944⟩ K _ A m hm
  obtain h₀ | hg := Nat.eq_zero_or_pos A.dim
  · obtain ⟨ψ, hψ, aux_sym_5928⟩ := AuxNs6221.ring_hom_exists_of_alg_hom_lem (algebraMap K aux_sym_7787) ((K₀.small K A).1 h₀).2 h₀
      (m.coeff : A.auxDef_212) (fun j => m.coord j) (by simpa using m.coeff_ne_zero)
    have r := AuxNs6221.aux_lem_30748 K₀.aux_sym_6498 K₀.aux_sym_512 hψ m hm
    exact ⟨aux_sym_7787, _, _, ψ, algHomDef_32, hψ, aux_sym_5928, ⟨r.1, r.2.1, fun _ _ _ a b c _ _ =>
      .inl (by rw [algHomDef_32.injective c a rfl])⟩, fun _ _ _ _ _ => rfl⟩
  obtain ⟨_, τ, k, u, W, T, k₀, hτ, -, hu, -⟩ := aux_sym_5944 0 K A
  obtain ⟨M₀, h_step_23216, hω⟩ := K₀.aux_sym_4133
  have hM : 0 < 2 * k * M₀ A.dim := by have := h_step_23216 A.dim; positivity
  have aux_sym_8077 : Even (2 * k * M₀ A.dim) := (even_two.mul_right k).mul_right _
  obtain ⟨E, _, _, x, hx⟩ := K₀.aux_sym_7397 _ _ hM τ aux_sym_8077 hτ
  obtain ⟨φ₀, x₀, sp⟩ := hω _ _ hM τ aux_sym_8077 hτ E x hx hg (dvd_mul_left _ _)
  obtain ⟨F, _, _, ψ, j, b⟩ := hB _ _ hM τ aux_sym_8077 hτ E x hx K A _ k u hu ((dvd_mul_left k 2).mul_right _)
  obtain ⟨a⟩ := b.back
  have s := K₀.aux_sym_3355 E F a j _ φ₀ x₀ sp
  have r := AuxNs6221.aux_lem_30748 K₀.aux_sym_6498 K₀.aux_sym_512 b.closure m hm
  obtain ⟨c, hc⟩ := (s.2.2 _ _).1 r
  have sum := hS _ _ hM τ aux_sym_8077 hτ E x hx K F A _ u ψ j hg b
  obtain ⟨G, hG⟩ := hP K F A _ ψ _ b.closure sum
  obtain ⟨⟨Φ, _, _, i₁, i₂, -, -, -, φ', x', p, -, -, -, -, h_step_34343⟩, -⟩ := sum
  obtain ⟨w⟩ : Nonempty (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers K)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (NumberField.RingOfIntegers.not_isField K)⟩⟩
  obtain ⟨t, -⟩ := (K₀.aux_sym_9273 K (algebraMap K aux_sym_7787)).1 w
  exact ⟨F, _, _, ψ, G, b.closure, K₀.aux_sym_3304.1 E F a _ φ₀ x₀ _ _ c sp.2.1 hc, hI F G t _ _ _ Φ i₁ i₂ φ' x' r p h_step_34343, hG⟩

end aux_sym_5167.aux_sym_6953.AuxNs4104
