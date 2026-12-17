import Proofs.WittVector.WittMvpolySubmodule98

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : AuxStruct29 p α β κ)

private theorem witt_coeff_of_mvpoly_lem_5 {ι : Type} (n : ℕ) (z : ι → AuxNs265 p)
    (F : MvPolynomial ι (AuxNs265 p)) {j : ℕ}
    (hj : j < n) :
    ev (aux_sym_7932 p) (fun _ : ι => n) z ((eval₂ (WittVector.map C)
        (aux_sym_3790 p (fun _ : ι => n) (aux_sym_7932 p)) F).coeff j) =
      (eval z F).coeff j := by
  set e : AuxNs536 (aux_sym_7932 p) n ι →+* aux_sym_7932 p := (ev (aux_sym_7932 p) (fun _ : ι => n) z :
      AuxNs536 (aux_sym_7932 p) n ι →+* aux_sym_7932 p) with he
  have h1 : (WittVector.truncate n).comp ((WittVector.map e).comp (WittVector.map C)) =
      (WittVector.truncate n).comp (RingHom.id (AuxNs265 p)) := by
    ext w i
    simp [WittVector.coeff_truncate, WittVector.map_coeff, e]
  have h2 : (WittVector.truncate n) ∘ (WittVector.map e ∘ aux_sym_3790 p (fun _ : ι => n) (aux_sym_7932 p)) =
      (WittVector.truncate n) ∘ z := by
    funext l
    ext i
    simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, aux_sym_3790,
        WittVector.coeff_mk, i.2, ↓reduceDIte, e]
    exact aeval_X _ _
  have h3 : WittVector.truncate n (WittVector.map e
      (eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_7932 p)) F)) =
      WittVector.truncate n (eval z F) := by
    rw [eval₂_comp_left, eval₂_comp_left, h1, h2]
    exact (eval₂_comp_left (WittVector.truncate n) (RingHom.id _) z F).symm
  have h4 := congrArg (fun w => TruncatedWittVector.coeff (⟨j, hj⟩ : Fin n) w) h3
  simpa [WittVector.coeff_truncate, WittVector.map_coeff, e] using h4

private theorem eq_zero_of_eval_lem (x : (α ⊕ β) ⊕ Bool → AuxNs265 p)
    (hx : ∀ i, eval x (mvpolyOptionDef_24 D.den D.num D.ρ i) = 0)
    {G : AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool)} (hG : G ∈ D.submoduleDef_32) :
        ev (aux_sym_7932 p) (fun _ => D.n) x G = 0 := by
  obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hG
  have hcomp : (ev (aux_sym_7932 p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
      (ev (aux_sym_7932 p) (fun _ : Option (β ⊕ κ) => D.n) D.aux_sym_359) = aeval fun _ => (0 : aux_sym_7932 p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, aeval_X]
    change ev (aux_sym_7932 p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x (aeval _ (X v)) = 0
    rw [aeval_X, AuxStruct29.aux_sym_359, witt_coeff_of_mvpoly_lem_5 _ _ _ v.2, hx, WittVector.zero_coeff]
  have h0 : m.coeff 0 = 0 := by
    by_contra h
    have := ((mem_restrictSupport_iff (aux_sym_7932 p)).1 hm.1) (mem_support_iff.2 h)
    simp [aux_sym_377] at this
    norm_num at this
  change ((ev (aux_sym_7932 p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
    (ev (aux_sym_7932 p) (fun _ : Option (β ⊕ κ) => D.n) D.aux_sym_359)) m = 0
  rw [hcomp, aeval_zero', constantCoeff_eq, h0, map_zero]

private theorem aux_le_lem_272 (b : ℝ) (m : ℕ) : D.aux_decl_369 b ^ m ≤ D.aux_decl_369 (m * b) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Submodule.one_le.2 D.aux_mem_lem_2571
  | succ m ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans ((D.aux_le_lem_8420 _ _).trans
        (D.aux_le_lem_24 (by push_cast; linarith)))

private theorem coeff_eval_lem_2 (x : (α ⊕ β) ⊕ Bool → AuxNs265 p) :
    ev (aux_sym_7932 p) (fun _ => D.n) x (D.aux_sym_8958 D.coeffDef_34) =
      (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 ^ p ^ (D.n - 1) := by
  have hinj : Function.Injective fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool) :=
    fun a b h => Sum.inl_injective (Sum.inl_injective h)
  rw [AuxStruct29.aux_sym_8958, (D.aux_sym_6574 _ hinj).2.2.1 (aux_sym_7932 p) x, AuxStruct29.coeffDef_34, map_pow, wittMvpolyRingHomDef,
      coe_eval₂Hom,
    MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) (witt_coeff_of_mvpoly_lem_5 D.n _ D.den D.aux_sym_974)

theorem coeff_eval_eq_zero_of_submodule_lem (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (h𝒞 : D.submodule_aux_3 𝒞)
    (h_step_3455 : D.AuxNs4199 𝒞 D.len)
    (x : (α ⊕ β) ⊕ Bool → AuxNs265 p) (hx : ∀ i, eval x (mvpolyOptionDef_24 D.den D.num D.ρ i) = 0)
    (h_step_12634 : mvpolyPrimeDef_17 p D.n (3 * D.len) D.k' x
        (mvpolyOptionDef_24 D.den D.num D.ρ) D.aux_sym_195 D.aux_sym_10904 D.τ D.bound) :
    (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 = 0 := by
  obtain ⟨-, -, h1⟩ := h𝒞
  have aux_sym_5406 := Submodule.pow_mem_pow _ h1 ((D.H + 2) ^ D.len)
  rw [one_pow, mul_pow] at aux_sym_5406
  have aux_sym_3753 : (1 : D.Field) ∈ (𝒞 D.len ⊔ D.aux_decl_31) ^ ((D.H + 2) ^ D.len) * D.aux_decl_369
      (D.aux_sym_9082 D.len) :=
    mul_le_mul' le_rfl ((D.aux_le_lem_272 _ _).trans
        (D.aux_le_lem_24 (by exact_mod_cast D.aux_le_lem_7114))) aux_sym_5406
  have hQ := h_step_3455 1 aux_sym_3753 (D.coeffDef_34 ^ D.auxDef_9520) (by rw [map_pow, mul_one])
  have aux_sym_398 : ev (aux_sym_7932 p) (fun _ => D.n) x (D.aux_sym_8958 (D.coeffDef_34 ^ D.auxDef_9520)) = 0 := by
    refine Submodule.mul_induction_on (C := fun y => ev (aux_sym_7932 p) (fun _ => D.n) x y = 0) hQ
      (fun a ha b _ => ?_) (fun a b ha hb => ?_)
    · have ha0 : ev (aux_sym_7932 p) (fun _ => D.n) x a = 0 := by
        obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 ha
        rw [map_add, h_step_12634 s hs, D.eq_zero_of_eval_lem x hx hr, add_zero]
      rw [map_mul, ha0, zero_mul]
    · rw [map_add, ha, hb, add_zero]
  rw [map_pow, map_pow, D.coeff_eval_lem_2] at aux_sym_398
  exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero aux_sym_398)

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793
