import Proofs.Padic.PadicMvpolyMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.aux_sym_9917
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_4958 W Ab PadicInt IntermediateField
open AuxNs2111.M hiding aux_eq_lem_10227 aux_eq_lem_2050
open AuxNs2111 (aux_sym_5908 aux_sym_7954 aux_decl_331)
open E (AuxStruct297)

theorem gen (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) (base : aux_sym_9078.auxDef_369) (a1 : aux_sym_9078.auxDef_7294) (aux_sym_3338 : aux_sym_9078.aux_sym_7320.auxDef_7556) (c2 : aux_sym_2859.auxDef_11752) (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_10256 : F.aux_sym_3740)
    (aux_sym_5655 : F.AuxNs5713) (aux_sym_8463 : aux_sym_2902.auxDef_10222) (hk : aux_sym_2902.aux_sym_7685) (aux_sym_6886 : aux_sym_2902.aux_sym_4958) (sk : aux_sym_2902.auxDef_5028) (fin : AuxNs5964.auxDef_5734) (S : aux_sym_10109) : auxDef_701 S := by
  intro _ _ fx aux_sym_6360 pl aux_sym_6786 re sp _ s0 ht rk aux_sym_7835 aux_sym_1303 D y k l hl P i U 𝔢 d
  have aux_sym_1305 : ∀ c : ℂ, (∀ σ : aux_sym_5908, σ c = c) → ∃ q : ℚ, (q : ℂ) = c := fun c h => by
    obtain ⟨k', _, -, r, m⟩ := f1 ⊥ Unit (fun _ => c) {fun _ => c} fun σ _ => Finset.mem_singleton.2 (funext fun _ => h σ)
    rw [IntermediateField.finrank_bot, Finset.card_singleton] at r
    exact IntermediateField.mem_bot.1 ((IntermediateField.finrank_eq_one_iff.1 (r.antisymm Module.finrank_pos)).le (m ()))
  obtain ⟨-, m, -, kl⟩ := (aux_sym_6786 D).choose_spec y i.1
  obtain ⟨g₀, -, ρ₀, τ₀, i₀, r, u₀, c₀⟩ := (re D).choose_spec y U 𝔢 d
  obtain ⟨c, aux_sym_7835⟩ := aux_sym_7835 D g₀
  obtain ⟨g, -, ρ, τ, j, k₁, h, le, f₁, -, int, aux_sym_7835⟩ := aux_sym_7835 y k U _ ρ₀ τ₀ i₀ r i u₀ c₀ (aux_sym_10256 D U y d.2.1.1).1.choose_spec
  refine aux_sym_229 fx aux_sym_1305 d m (kl _ _ d).1 (kl _ _ d).2.1 h (aux_sym_1303 D y k l P i).2.1 (aux_sym_1303 D y k l P i).1.1 (fun x p =>
    Set.mem_of_eq_of_mem (eq_of_ring_hom_complex_lem_105 P.j x).symm (aux_sym_5170 P aux_sym_6360 (rk D y k 𝔢 i d.1 l x p))) (aux_sym_9449 P aux_sym_6360 pl fin ht i)
    (fun N B n1 aux_sym_6544 aux_sym_1186 aux_sym_9071 aux_sym_9878 => ?_) _ rfl
  have mk : ∀ σ ∈ aux_sym_2949 k₁, ∃ (a : aux_sym_5046 D.n ℤ_[l]), ∃ u v, aux_sym_7954 (S.C D) σ y y a ∧ (S.C D).AuxNs1714 σ y y u ∧ aux_sym_9078.AuxNs1714 σ τ τ v ∧
      aux_sym_9078.AuxNs1940 3 (v 3) 1 ∧ AuxNs449 U ρ u v := fun σ s => by
    obtain ⟨a, u, p⟩ := exists_of_subfield_complex_lem (p := l) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z m => s z (le m)
    obtain ⟨v, q⟩ := aux_sym_7835 σ u s p.1
    exact ⟨a, u, v, ⟨u, p⟩, p.1, q⟩
  obtain ⟨D', ρ', π, s⟩ := s0 g
  have := adjoin.finiteDimensional ((S.C D').base 3 three_pos dvd_rfl).2.isIntegral
  have aux_sym_2634 : (S.C D').ζ 3 ∈ k₁ ⊔ ℚ⟮(S.C D').ζ 3⟯ := le_sup_right (a := k₁) (mem_adjoin_simple_self _ _)
  obtain ⟨k₃, f₃, h_step_29018, -, r₃⟩ := f1 (k₁ ⊔ ℚ⟮(S.C D').ζ 3⟯) (_ × _) (fun p => (S.C D').θ 3 (π τ) p.1 / (S.C D').θ 3 (π τ) p.2) {_}
    fun σ p => Finset.mem_singleton.2 (funext fun q => by
      obtain ⟨-, -, v, -, -, v1, v2, -⟩ := mk σ fun a m => p a (le_sup_left (a := k₁) m)
      obtain ⟨-, ⟨w, m, -⟩, -⟩ := complex_eq_lem_646 P s (C := S.C D') hk aux_sym_6886 sk (p _ aux_sym_2634) v1 v2 (aux_lem_12302 v1).choose_spec
      exact (map_div₀ σ _ _).trans (aux_sym_2902.aux_sym_6501.aux_lem_26092 (((S.C D').ex 3 σ three_pos dvd_rfl (p _ aux_sym_2634)).2 _ _ w m
        ((S.C D').wf _ _ _ _ m).2.2.1).2.2 q.1 q.2).symm)
  have i' : (S.C D').AuxStruct101 k₃ (π τ) := ⟨s.2.2.2.2.1.1 h.re.2.1, f₃, h_step_29018 aux_sym_2634, fun a b => r₃ (a, b)⟩
  obtain ⟨E, aux_sym_9634, dp⟩ := deep l fin i
  obtain ⟨E', h_step_43305, h_step_44716⟩ := deep l fin i'
  obtain ⟨k₄, f₄, op⟩ := aux_mem_lem_705 l1 aux_sym_1247 base a1 aux_sym_3338 c2 f1 (k := k₁) (τ := τ) ⟨f₁, fun σ p => let ⟨_, _, v, q⟩ := mk σ p; ⟨v, q.2.2.1⟩⟩
    (aux_decl_188 (p := l) (j := 2))
  have aux_sym_8265 : ∀ {k k' : AuxStruct297}, k ≤ k' → aux_sym_2949 k' ≤ aux_sym_2949 k := fun e _ p a m => p a (e m)
  obtain ⟨t, -, st⟩ := (sp g).choose_spec (k₃ ⊔ k₄ ⊔ (E ⊔ E')) τ (aux_decl_375 h.re) ⟨inferInstance, fun σ p =>
    (op σ (aux_sym_8265 (le_sup_right.trans le_sup_left) p)).imp fun _ => And.left⟩ (aux_lem_27770 l1 h.re) (aux_le_lem_6702 aux_sym_10256 h ((aux_sym_5655 D U y).2 d.2.1).2.1
      ((le_sup_right.trans d.2.2.1.le).trans (le_sup_right.trans m.ge)))
  have k := aux_sym_4680 P l1 aux_sym_1247 (U := U) (ρ := ρ) st (W := B.toSubmodule.restrictScalars P.O) fun σ p _ _ => by
    have p₃ := aux_sym_8265 (le_sup_left.trans le_sup_left) p
    have p₁ := aux_sym_8265 (le_sup_left.trans h_step_29018) p₃
    obtain ⟨v, v1, v2, v3⟩ := op σ (aux_sym_8265 (le_sup_right.trans le_sup_left) p)
    obtain ⟨b, hb⟩ := aux_lem_12302 (l := l) v1
    obtain ⟨e, he⟩ := aux_eq_lem_5919 ((hb 2).trans ((aux_sym_9078.aux_sym_7320.aux_iff_lem_503.1 v3).trans ((map_one _).trans (map_one _).symm)))
    obtain ⟨Λ, lb⟩ := (aux_sym_6360 l _ P.j).1 (b.map Coe.ringHom) fun a a' => by
      rw [← map_one (Coe.ringHom (p := l)).mapMatrix, ← RingHom.mapMatrix_apply, ← map_sub, he]
      change ‖(l : ℤ_[l]) ^ 2 * e a a'‖ ≤ _
      rw [norm_mul, norm_pow, PadicInt.norm_p, inv_pow]
      exact mul_le_of_le_one_right (by positivity) (norm_le_one _)
    obtain ⟨aux_sym_8407, -, aux_sym_6691⟩ := (aux_sym_6360 l _ P.j).2.1 _ _ lb
    obtain ⟨a, u, w, aux_sym_9440, mu, aux_sym_3055, aux_sym_2416, aux_sym_4870⟩ := mk σ p₁
    obtain ⟨x, x1, -, aux_sym_9368⟩ := aux_sym_2322 P aux_sym_6360 aux_sym_9440 (aux_sym_8265 le p₁) (dp σ (aux_sym_8265 (le_sup_left.trans le_sup_right) p) a aux_sym_9440)
    obtain ⟨a', ma', aux_sym_8248⟩ := complex_eq_lem_646 P s (C := S.C D') hk aux_sym_6886 sk (p₃ _ i'.2.2.1) v1 v2 hb
    obtain ⟨x', aux_sym_2778, -, y2⟩ := aux_sym_2322 P aux_sym_6360 ma' p₃ (h_step_44716 σ (aux_sym_8265 (le_sup_right.trans le_sup_right) p) a' ma')
    refine ⟨b, ⟨v, v1, v2, hb⟩, aux_mem_lem_1247 (B := B) (s := {Λ}) P.j (fun _ e => e ▸ aux_sym_9878 _ (mem_of_submodule_complex_lem_6 s aux_sym_1305 v1.src n1 aux_sym_6544 aux_sym_1186 aux_sym_9071 ((aux_sym_1303 D' _ k₃ l P i').1.1 y2)
      (aux_sym_6162 P aux_sym_2778 aux_sym_6691 fun z _ => ⟨aux_lem_3956.2 fun _ => trivial, aux_sym_8248 z⟩)) _ aux_sym_9368 (aux_sym_6162 P x1 aux_sym_6691 fun z q => ⟨aux_decl_445 P aux_sym_8463 d.2.1 aux_sym_9440 q,
        aux_eq_lem_7824 P aux_sym_8463 d.2.1 c.factorial_ne_zero int aux_sym_9440 mu (aux_lem_5135 l1 aux_sym_1247 ⟨v, v1, v2, hb⟩ aux_sym_3055 aux_sym_2416) aux_sym_4870 z q⟩))
      (aux_sym_8407 ▸ Algebra.self_mem_adjoin_singleton _ _)⟩
  refine (complex_iff_of_submodule_lem (W := B.toSubmodule.comap (aux_sym_6249 ρ ℂ))).2 fun a p => ?_
  obtain ⟨A, e⟩ := int a p
  have q := complex_iff_of_submodule_lem.1 le_rfl a p
  have := k _ (Submodule.smul_mem _ (c.factorial : ℂ) q) fun u v => by
    rw [map_smul, ← complex_eq_lem_20, complex_eq_lem_441, aux_eq_lem_6151]
    exact Set.mem_of_eq_of_mem (by simpa [aux_sym_9078.aux_sym_345] using (congrArg (fun M => (M u v : ℂ)) e).symm) (intCast_mem P.O (A u v))
  rw [map_smul, smul_smul] at this
  exact (B.toSubmodule.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 st.1.1.ne') (Nat.cast_ne_zero.2 c.factorial_ne_zero))).1 this

end aux_sym_6671.aux_sym_3199.aux_sym_9917
