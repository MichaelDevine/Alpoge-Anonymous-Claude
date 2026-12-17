module
public import Proofs.WittVector.WittMvpolyPoly4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs272
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_286
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

theorem aux_sym_3449 {x y : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K 1 x) (h : x ≤ y) : Q ∈ submoduleDef_45 p dep K 1 y :=
  aux_sym_6919.2 fun b hb => (aux_sym_6919.1 hQ b hb).trans h

theorem aux_mem_lem_748 {Q : AuxStruct4 K dep} {k : ℕ} (hQ : Q ∈ submoduleDef_45 p dep K 1 k) (a : ℕ) :
    Q ^ a ∈ submoduleDef_45 p dep K 1 ((a * k : ℕ) : ℝ) := by
  have h := aux_mem_lem_1507 hQ a
  push_cast
  exact h

end degree

theorem aux_lem_11466 {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (κ : aux_sym_371 Φ B s) {l E p n : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin s => n}
    {R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxStruct14 Φ s => n} (h : κ.AuxNs781 𝓜 l E p n c Q R) (a : ℕ) :
    aux_sym_371.AuxNs781 𝓜 { κ with N := a * κ.N } (a * l) (a * E) p n c (Q ^ a) (R ^ a) := by
  intro S _ _ T Θ v u c' hdl hW aux_sym_6589
  have key := h S T Θ v u hdl hW aux_sym_6589
  have hg : aux_sym_371.aux_sym_5421 𝓜 { κ with N := a * κ.N } (a * l) (a * E) v u = aux_sym_371.aux_sym_5421 𝓜 κ l E v u ^ a := by
    show v (𝓜.aux_sym_4184 κ.frame) ^ (a * l) * v κ.top ^ (a * E) * (((u κ.side)⁻¹ ^ (a * κ.N) : (WittVector p S)ˣ) :
        WittVector p S) = (v (𝓜.aux_sym_4184 κ.frame) ^ l * v κ.top ^ E * (((u κ.side)⁻¹ ^ κ.N : (WittVector p S)ˣ) :
        WittVector p S)) ^ a
    rw [mul_pow, mul_pow, ← Units.val_pow_eq_pow_val, ← pow_mul', ← pow_mul', ← pow_mul']
  have hc : ∀ x : WittVector p S, (x ^ a).coeff 0 = x.coeff 0 ^ a := fun x => map_pow WittVector.constantCoeff x a
  have ht : aux_sym_371.aux_sym_8097 𝓜 { κ with N := a * κ.N } v u = aux_sym_371.aux_sym_8097 𝓜 κ v u := rfl
  rw [map_pow, map_pow, key, hg, ht, hc]
  ring

theorem aux_lem_22544 : auxDef_11868 := by
  intro taylor elim γ Φ B _ s 𝓜 I hM hC n hn
  obtain ⟨D', hD'⟩ := taylor γ Φ B s 𝓜 I hM hC n (2 * (s + 1) * n) hn
  refine ⟨D', fun k a => ?_⟩
  obtain ⟨e₀, he₀⟩ := elim s n (a * k) hn
  refine ⟨max e₀ (a * k + D'), fun p _ hp c hc Q₀ h_step_38679 hk => ?_⟩
  obtain ⟨m, J, A, h, hh, aux_sym_8921, h_step_36098, h_step_46070⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp) (aux_sym_1256.aux_sym_7932 p)
    (Q₀ ^ a) (pow_ne_zero a h_step_38679) (aux_mem_lem_748 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, aux_sym_8921.trans (le_max_left _ _), h_step_36098, fun i =>
    ⟨aux_sym_3449 (h_step_46070 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a) (R₀ ^ a)
    (aux_mem_lem_748 hR₀ a) (aux_lem_11466 𝓜 κ hF a) (J i) (h_step_46070 i).1
  exact ⟨R', aux_sym_3449 hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end aux_sym_5167.V.AuxNs272
