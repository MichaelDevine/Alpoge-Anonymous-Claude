import Proofs.ZMod.ZmodPrimeFinset

noncomputable section
namespace aux_sym_5167.E.AuxNs3967.aux_sym_8188
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

theorem le_of_zmod_prime_lem_3 (h_step_54047 : zmodPrimeEvalDef) (h_step_51250 : sumDef_189) (h_step_51366 : auxDef_7411) {T : aux_sym_5167.AuxNs4834} {s : AuxStruct286} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : AuxNs1724 T s m dp w ε) (hH : AuxNs327 T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} (ζ : AuxNs1028.AuxNs5297 W T.n)
    (σ : ℝ) (E : G.AuxStruct196 T.dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_step_21885 : L.listEvalDef T (aux_sym_4681 T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)) (h₁ : up T s b u ∈ aux_sym_4681 T s)
    (h₂ : (up T s b u ⊓ up T s b' u') ∈ aux_sym_4681 T s) :
    |AuxStruct315.rel (L.ev T b u) (L.ev T b' u') - AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' u) (G.aux_sym_7206 s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have aux_sym_6767 := (h_step_51250 T s m hH).1
  have aux_sym_2965 : ∀ x ∈ aux_sym_4681 T s, (aux_decl_877 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (aux_sym_6767 x hx).2 hw) hε
  have e₁ := le_trans (h_step_21885 _ h₁) (aux_sym_2965 _ h₁)
  have e₂ := le_trans (h_step_21885 _ h₂) (aux_sym_2965 _ h₂)
  rw [h_step_54047 T s p W ζ σ E y' hy b u, h_step_54047 T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (h_step_51366 (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm

theorem aux_lem_23769 : auxDef_11796 := by
  intro h_step_54047 h_step_51250 h_step_51366 T s m dp w ε L hH hε hw p _ _ W ζ σ E y' hy h_step_21885 r hr
  have hmem := (h_step_51250 T s m hH).2.2 r hr
  have key := le_of_zmod_prime_lem_3 h_step_54047 h_step_51250 h_step_51366 L hH hε hw ζ σ E y' hy h_step_21885
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end aux_sym_5167.E.AuxNs3967.aux_sym_8188
