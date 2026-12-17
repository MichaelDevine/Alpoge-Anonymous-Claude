import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

private lemma mvpoly_lem_168 {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    aux_sym_388 n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

private lemma mvpoly_lem_268 {σ : Type} (n : ℕ) : aux_sym_388 n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma aux_lem_27174 {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    aux_sym_388 n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact mvpoly_lem_268 n
  · exact mvpoly_lem_168 hn _

private lemma aux_eq_lem_5960 (hF : prodDef_80) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : aux_sym_758 s r φ → R) (E : R) (hE : aux_sym_636 c x (aux_decl_360 P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : aux_sym_636 c x a = E * aux_sym_636 c x (aux_decl_9 P 𝓛 g 0 a) := by
  have h_step_42058 : E * ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ aux_sym_203 g = 1 := by
    rw [mul_comm]
    simpa [aux_decl_360, map_prod, map_pow] using hE
  have h := hF R (auxDef_14162 s r φ) (fun i => aux_sym_636 c x (auxDef_3914 P 𝓛 i)) (aux_sym_203 g) 0 E
    (aux_sym_636 c x a) (fun _ => Nat.zero_le _) h_step_42058
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [aux_decl_9, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm

theorem aux_lem_9187 : mvpolyDef_224 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr h_step_1308 R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, aux_sym_388 ((g + 2) ^ 4) a → q (aux_sym_636 c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, aux_eq_lem_5960 hF P 𝓛 g c x E hE a⟩
  have aux_sym_6188 : ∀ j f i, q (E * aux_sym_636 c x (auxDef_11667 P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (h_step_1308 j f i).1, rfl⟩
  have aux_sym_4111 : ∀ j f i a, auxDef_11667 P 𝓛 g j f i = aux_decl_9 P 𝓛 g 0 a → q (aux_sym_636 c x a) :=
    fun j f i a h => ⟨_, (h_step_1308 j f i).1, by rw [h]; exact aux_eq_lem_5960 hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (mvpoly_lem_168 hpos _), fun k => free _ (mvpoly_lem_168 hpos _)⟩,
    fun a => ⟨free _ (mvpoly_lem_168 hpos _), free _ (aux_lem_27174 hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact aux_sym_4111 0 f (.inl (.inl (.inl none))) _ rfl
  · exact aux_sym_6188 0 f _
  · exact aux_sym_6188 0 f _
  · exact aux_sym_6188 _ f _
  · exact aux_sym_4111 0 f (.inr none) _ rfl
  · exact aux_sym_4111 (j.getD 0) f (.inr (some q')) _ rfl

end aux_sym_5167.AuxNs1036
