module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField10
public import Proofs.Complex.ZmodComplexEq

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs791

open aux_sym_4157 Matrix WeierstrassCurve

namespace AuxNs5288

variable {n : ℕ} [NeZero n]

theorem aux_mem_lem_1221 (Λ : PeriodPair) (m k : ℤ) : m • Λ.ω₁ + k • Λ.ω₂ ∈ Λ.lattice :=
  Submodule.mem_span_pair.2 ⟨m, k, rfl⟩

theorem zmod_mem_lem_2 (Λ : PeriodPair) (c : Fin 2 → ℤ) :
    (c 0 * Λ.ω₁ + c 1 * Λ.ω₂) / n - aux_sym_728 Λ (fun i => (c i : ZMod n)) ∈ Λ.lattice := by
  have aux_sym_6589 : ∀ i, (((c i : ZMod n).val : ℕ) : ℂ) = c i - n * ((c i / n : ℤ) : ℂ) := by
    intro i
    have hz : (((c i : ZMod n).val : ℕ) : ℤ) = c i - n * (c i / n) := by
      rw [ZMod.val_intCast, Int.emod_def]
    have := congrArg (Int.cast : ℤ → ℂ) hz
    push_cast at this
    exact this
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : (c 0 * Λ.ω₁ + c 1 * Λ.ω₂) / n - aux_sym_728 Λ (fun i => (c i : ZMod n)) =
      (c 0 / n : ℤ) • Λ.ω₁ + (c 1 / n : ℤ) • Λ.ω₂ := by
    simp only [aux_sym_728, aux_sym_6589, zsmul_eq_mul]
    field_simp
    ring
  rw [key]
  exact aux_mem_lem_1221 Λ _ _

theorem mem_of_zmod_lem_9 (Λ : PeriodPair) (a b : Fin 2 → ZMod n) :
    aux_sym_728 Λ a + aux_sym_728 Λ b - aux_sym_728 Λ (a + b) ∈ Λ.lattice := by
  have h := zmod_mem_lem_2 (n := n) Λ (fun i => ((a i).val : ℤ) + (b i).val)
  have hc : (fun i => ((((a i).val : ℤ) + (b i).val : ℤ) : ZMod n)) = a + b := by
    funext i
    simp
  simp only [hc] at h
  convert h using 2
  simp only [aux_sym_728]
  push_cast
  ring

theorem mem_of_zmod_lem_16 (Λ : PeriodPair) (a : Fin 2 → ZMod n) :
    n • aux_sym_728 Λ a ∈ Λ.lattice := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : n • aux_sym_728 Λ a = ((a 0).val : ℤ) • Λ.ω₁ + ((a 1).val : ℤ) • Λ.ω₂ := by
    simp only [aux_sym_728, nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    field_simp
  rw [key]
  exact aux_mem_lem_1221 Λ _ _

theorem zmod_eq_of_complex_lem {G : Type*} [AddCommGroup G] (Λ : PeriodPair) (φ : ℂ →+ G)
    (aux_sym_5181 : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice) (n : ℕ) [NeZero n] :
    ∃ ψ : (Fin 2 → ZMod n) →+ G, ∀ a, ψ a = φ (aux_sym_728 Λ a) :=
  ⟨AddMonoidHom.mk' (fun a => φ (aux_sym_728 Λ a)) fun a b => by
    have h := (aux_sym_5181 _).2 (mem_of_zmod_lem_9 Λ a b)
    rw [map_sub, map_add, sub_eq_zero] at h
    exact h.symm, fun _ => rfl⟩

noncomputable def auxDef_91 (W : WeierstrassCurve aux_sym_335) :
    W.toAffine.Point →+ (W.map (algebraMap aux_sym_335 ℂ)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.map (W' := W) (S := aux_sym_335) (Algebra.ofId aux_sym_335 ℂ)

theorem injective_of_weierstrass_lem (W : WeierstrassCurve aux_sym_335) : Function.Injective (auxDef_91 W) :=
  WeierstrassCurve.Affine.Point.map_injective _

theorem mem_of_weierstrass_alg_hom_lem_2 (h_step_4202 : weierstrassAlgHomPrimeDef) {W : WeierstrassCurve aux_sym_335} (hΔ : W.Δ ≠ 0)
    {q : ℕ} (hq : q.Prime) (P : (W.map (algebraMap aux_sym_335 ℂ)).toAffine.Point) (hP : q • P = 0) :
    P ∈ (auxDef_91 W).range := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨⟨x', rfl⟩, y', rfl⟩ := h_step_4202 W q x y h hΔ hq hP
    exact ⟨.some x' y' ((WeierstrassCurve.Affine.baseChange_nonsingular (W := W) (Algebra.ofId aux_sym_335 ℂ).injective x' y').mp h), rfl⟩

theorem aux_lem_477 {G : Type*} [AddCommGroup G] {W : WeierstrassCurve aux_sym_335}
    (ψ : G →+ (W.map (algebraMap aux_sym_335 ℂ)).toAffine.Point) (hψ : ∀ g, ψ g ∈ (auxDef_91 W).range) :
    ∃ e : G →+ W.toAffine.Point, ∀ g, auxDef_91 W (e g) = ψ g := by
  let E := AddMonoidHom.ofInjective (injective_of_weierstrass_lem W)
  refine ⟨E.symm.toAddMonoidHom.comp (ψ.codRestrict _ hψ), fun g => ?_⟩
  have := congrArg Subtype.val (E.apply_symm_apply ⟨ψ g, hψ g⟩)
  simp only [E, AddMonoidHom.ofInjective_apply] at this
  exact this

noncomputable def weierstrassDef_26 {W : WeierstrassCurve aux_sym_335} : W.toAffine.Point → aux_sym_335
  | .zero => 0
  | .some x _ _ => x + W.b₂ / 12

noncomputable def weierstrassDef_59 {W : WeierstrassCurve aux_sym_335} : W.toAffine.Point → aux_sym_335
  | .zero => 0
  | .some x y _ => 2 * y + W.a₁ * x + W.a₃


theorem weierstrass_complex_eq_of_alg_hom_lem {W : WeierstrassCurve aux_sym_335} {Λ : PeriodPair}
    {φ : ℂ →+ (W.map (algebraMap aux_sym_335 ℂ)).toAffine.Point} (aux_sym_5181 : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (aux_sym_1515 : ∀ z ∉ Λ.lattice, ∃ h, φ z = .some (Λ.weierstrassP z - (W.map (algebraMap aux_sym_335 ℂ)).b₂ / 12)
      ((Λ.derivWeierstrassP z - (W.map (algebraMap aux_sym_335 ℂ)).a₁ *
        (Λ.weierstrassP z - (W.map (algebraMap aux_sym_335 ℂ)).b₂ / 12) -
          (W.map (algebraMap aux_sym_335 ℂ)).a₃) / 2) h)
    {P : W.toAffine.Point} {z : ℂ} (hPz : auxDef_91 W P = φ z) :
    (weierstrassDef_26 P : ℂ) = Λ.weierstrassP z ∧ (weierstrassDef_59 P : ℂ) = Λ.derivWeierstrassP z := by
  by_cases hz : z ∈ Λ.lattice
  · have hP : P = 0 := injective_of_weierstrass_lem W (by rw [hPz, map_zero, (aux_sym_5181 z).2 hz])
    subst hP
    exact ⟨(Λ.weierstrassP_coe ⟨z, hz⟩).symm, (Λ.derivWeierstrassP_coe ⟨z, hz⟩).symm⟩
  · obtain ⟨h, hφ⟩ := aux_sym_1515 z hz
    rcases P with _ | ⟨x, y, hxy⟩
    · exact absurd ((aux_sym_5181 z).1 (hPz.symm.trans (map_zero _))) hz
    · rw [hφ] at hPz
      change WeierstrassCurve.Affine.Point.some (algebraMap aux_sym_335 ℂ x) (algebraMap aux_sym_335 ℂ y) _ = _
        at hPz
      obtain ⟨hx, hy⟩ := WeierstrassCurve.Affine.Point.some.inj hPz
      rw [map_b₂] at hx hy
      rw [map_a₁, map_a₃] at hy
      change algebraMap aux_sym_335 ℂ (x + W.b₂ / 12) = _ ∧
        algebraMap aux_sym_335 ℂ (2 * y + W.a₁ * x + W.a₃) = _
      simp only [map_add, map_mul, map_div₀, map_ofNat]
      constructor
      · linear_combination hx
      · linear_combination 2 * hy + algebraMap aux_sym_335 ℂ W.a₁ * hx

theorem eq_of_weierstrass_ring_hom_lem_26 {W : WeierstrassCurve aux_sym_335} {σ : aux_sym_335 ≃ₐ[ℚ] aux_sym_335}
    (hW : W.map (σ : aux_sym_335 →+* aux_sym_335) = W) {P Q : W.toAffine.Point} (hPQ : weierstrassAlgHomDef_5 σ P Q) :
    σ (weierstrassDef_26 P) = weierstrassDef_26 Q ∧ σ (weierstrassDef_59 P) = weierstrassDef_59 Q := by
  have hb : σ W.b₂ = W.b₂ := by simpa using congrArg WeierstrassCurve.b₂ hW
  have h1 : σ W.a₁ = W.a₁ := by simpa using congrArg WeierstrassCurve.a₁ hW
  have h3 : σ W.a₃ = W.a₃ := by simpa using congrArg WeierstrassCurve.a₃ hW
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨x, y, h, h', rfl, rfl⟩
  · exact ⟨map_zero σ, map_zero σ⟩
  · simp only [weierstrassDef_26, weierstrassDef_59, map_add, map_mul, map_div₀, map_ofNat, hb, h1, h3]
    exact ⟨trivial, trivial⟩

end AuxNs5288

open AuxNs5288 in
theorem aux_lem_5808 : AuxNs5288 := by
  intro h_step_53932 h_step_4202 hAdd W Λ p _ hΔ hp hL
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨φ, hsurj, aux_sym_5181, aux_sym_1515⟩ := h_step_53932 _ Λ hL
  have hrange : ∀ (q : ℕ) [NeZero q], q.Prime → ∀ a : Fin 2 → ZMod q,
      φ (aux_sym_728 Λ a) ∈ (auxDef_91 W).range := fun q _ hq a =>
    mem_of_weierstrass_alg_hom_lem_2 h_step_4202 hΔ hq _ (by rw [← map_nsmul, (aux_sym_5181 _).2 (mem_of_zmod_lem_16 Λ a)])
  obtain ⟨ψ, hψ⟩ := zmod_eq_of_complex_lem Λ φ aux_sym_5181 p
  obtain ⟨χ, hχ⟩ := zmod_eq_of_complex_lem Λ φ aux_sym_5181 2
  obtain ⟨e, he⟩ := aux_lem_477 ψ fun a => hψ a ▸ hrange p Fact.out a
  obtain ⟨T, hT⟩ := aux_lem_477 χ fun h => hχ h ▸ hrange 2 Nat.prime_two h
  have hsum : ∀ h a, auxDef_91 W (T h + e a) = φ (aux_sym_8280 Λ h a) := by
    intro h a
    rw [map_add, hT, he, hχ, hψ, aux_sym_8280, map_add]
  refine ⟨e, fun h a => weierstrassDef_26 (T h + e a), fun h a => weierstrassDef_59 (T h + e a), ?_, ?_,
    fun h a => weierstrass_complex_eq_of_alg_hom_lem aux_sym_5181 aux_sym_1515 (hsum h a), ?_⟩
  · intro a b hab
    have hab' := congrArg (auxDef_91 W) hab
    rw [he, he, hψ, hψ] at hab'
    exact aux_lem_26142 p Λ a b ((aux_sym_5181 _).1 (by rw [map_sub, hab', sub_self]))
  · intro P hP
    obtain ⟨z, hz⟩ := hsurj (auxDef_91 W P)
    have hpz : p • z ∈ Λ.lattice := by
      rw [← aux_sym_5181, map_nsmul, hz, ← map_nsmul, hP, map_zero]
    obtain ⟨m, k, aux_sym_1068⟩ := Submodule.mem_span_pair.1 hpz
    have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
    have hzeq : z = (m * Λ.ω₁ + k * Λ.ω₂) / p := by
      rw [zsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul] at aux_sym_1068
      rw [eq_div_iff hn]
      linear_combination -aux_sym_1068
    have hsub := zmod_mem_lem_2 (n := p) Λ ![m, k]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
    rw [← hzeq] at hsub
    refine ⟨fun i => ((![m, k] i : ℤ) : ZMod p), injective_of_weierstrass_lem W ?_⟩
    rw [he, hψ, ← hz]
    have h0 := (aux_sym_5181 _).2 hsub
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  · intro σ g hW hfix hsend h a
    have h2 : 2 • T h = 0 := injective_of_weierstrass_lem W (by
      rw [map_nsmul, hT, hχ, ← map_nsmul, (aux_sym_5181 _).2 (mem_of_zmod_lem_16 Λ h), map_zero])
    have h_step_2437 : weierstrassAlgHomDef_5 σ (T h) (T h) := by
      rcases h_step_6216 : T h with _ | ⟨u, v, huv⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [h_step_6216] at h2
        obtain ⟨hu, aux_sym_6589⟩ := hfix u v huv h2
        exact Or.inr ⟨u, v, huv, by rw [hu, aux_sym_6589]; exact huv, rfl, by simp only [hu, aux_sym_6589]⟩
    exact eq_of_weierstrass_ring_hom_lem_26 hW (hAdd W σ hW _ _ _ _ h_step_2437 (hsend a))

end AuxNs3019.AuxNs6114.AuxNs791
