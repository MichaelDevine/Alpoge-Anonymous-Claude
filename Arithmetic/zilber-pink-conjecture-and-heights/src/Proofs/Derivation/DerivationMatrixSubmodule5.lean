import Proofs.Matrix.MatrixDetIdeal13
import Proofs.Derivation.DerivationPowerSeriesMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix
open aux_sym_7836 (AuxNs4060)
variable {n l p m : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : AuxStruct76 n m R} {x x' : R →+* A} {Y G G' : aux_sym_5046 n A} {φ : A →+* A} {ψ : B →+* B}

theorem both {Q Q' : ∀ (_ : ℕ) {n l : ℕ}, AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → Prop} (h : auxDef_4276 fun p _ _ H μ Λ _ => Q p H μ Λ)
    (h' : auxDef_4276 fun p _ _ H μ Λ _ => Q p H μ Λ → Q' p H μ Λ) : auxDef_4276 fun p _ _ H μ Λ _ => Q' p H μ Λ := fun n l H s =>
  let ⟨c, c0, a⟩ := h n l H s
  let ⟨c', _, b⟩ := h' n l H s
  ⟨c + c', by omega, fun Λ p μ hp e w => b Λ p μ hp (by omega) w (a Λ p μ hp (by omega) w)⟩
theorem of_ring_hom_lem_90 {I : Ideal A} {J : Ideal B} (h : aux_sym_6522 H a I x x' Y) (τ : A →+* B) (e : I ≤ J.comap τ) :
    aux_sym_6522 H a J (τ.comp x) (τ.comp x') (Y.map τ) := by
  obtain ⟨h, q, aux_sym_1323, aux_sym_1492⟩ := h
  refine ⟨fun f => map_sub τ _ _ ▸ e (h f), τ ∘ q, fun K => by simpa using congrArg τ (aux_sym_1323 K), fun k => (aux_sym_1492 k).mono fun N c i j => ?_⟩
  have := Ideal.le_comap_pow τ k (Ideal.pow_right_mono e k (c i j))
  simpa [Matrix.sum_apply] using this
theorem aux_sym_5684 (τ : A →+* B) : Ideal.span {(p : A)} ≤ (Ideal.span {(p : B)}).comap τ :=
  (Ideal.span_singleton_le_iff_mem _).2 (by rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)
theorem aux_lem_18129 (h : aux_sym_7528 p H a φ x G) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : aux_sym_7528 p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, y, rfl⟩ := h
  exact ⟨_, by rw [← RingHom.comp_assoc, e]; exact of_ring_hom_lem_90 y τ (aux_sym_5684 τ), Matrix.map_mul⟩
theorem of_ring_hom_lem_96 {k : aux_sym_5046 n A} (h : AuxStruct302 p H μ Λ a φ G x k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) :
    AuxStruct302 p H μ Λ a ψ (G.map τ) (τ.comp x) (k.map τ) :=
  ⟨of_ring_hom_lem_48 h.1 τ, aux_decl_667 h.2.1 τ, let ⟨_, b, c⟩ := h.2.2; ⟨_, aux_lem_18129 b τ e, aux_decl_902 c τ e⟩⟩
theorem aux_decl_266 (hp : p.Prime) (o : 3 < p) (P : AuxNs4262 p A) : aux_sym_6279 p (Ideal.span {(p : A)}) p := by
  have := P.2
  have m := Ideal.mem_span_singleton_self (p : A)
  obtain ⟨q, h⟩ := aux_sym_6671.aux_sym_6522.aux_decl_266 hp m (by omega)
  refine ⟨P.1, P.1, P.2, m, m, q, fun j => (h j).1, fun j => Ideal.mem_span_singleton.2 ((dvd_pow_self _ (by omega)).trans (h _).2),
    fun k => (Filter.eventually_ge_atTop (2 * k)).mono fun j e => ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ (by omega)).trans (h j).2
theorem aux_lem_9676 {ι : Type} (e : B ≃+ (ι → A)) (P : AuxNs4262 p A) : AuxNs4262 p B := by
  have := P.2
  have s : ∀ (k : ℕ) b i, e ((k : B) * b) i = k * e b i := fun k b i => by rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
  have d : ∀ (k : ℕ) b b', b ≡ b' [SMOD (Ideal.span {(p : B)} ^ k • ⊤ : Submodule B B)] ↔
      ∀ i, e b i ≡ e b' i [SMOD (Ideal.span {(p : A)} ^ k • ⊤ : Submodule A A)] := fun k b b' => by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← Nat.cast_pow,
      ← Pi.sub_apply, ← map_sub]
    refine ⟨fun ⟨c, h⟩ i => ⟨_, h ▸ s _ c i⟩, fun h => ?_⟩
    choose c h using h
    exact ⟨e.symm c, e.injective (funext fun i => by rw [s, h, e.apply_symm_apply])⟩
  have h1 : IsHausdorff (Ideal.span {(p : B)}) B := ⟨fun b h => e.injective (funext fun i =>
    IsHausdorff.eq_iff_smodEq.2 fun k => (d k _ _).1 (h k) i)⟩
  have h2 : IsPrecomplete (Ideal.span {(p : B)}) B := ⟨fun f h => by
    choose L hL using fun i => IsPrecomplete.prec (I := Ideal.span {(p : A)}) inferInstance (f := fun k => e (f k) i)
      fun c => (d _ _ _).1 (h c) i
    exact ⟨e.symm L, fun k => (d _ _ _).2 fun i => by rw [e.apply_symm_apply]; exact hL i k⟩⟩
  exact ⟨(Commute.isRegular_iff (Commute.all _)).2 fun b b' h => e.injective (funext fun i =>
    P.1.left ((s p b i).symm.trans ((congrArg (e · i) h).trans (s p b' i)))), ⟨⟩⟩
variable (p H μ Λ a) in
def derivationIdealRingHomDef_6 : Prop := ∀ (A : Type) [CommRing A] (φ : A →+* A) x, AuxNs4262 p A → Lift p φ → (∃! G, aux_sym_7528 p H a φ x G) ∧
  ∀ G, aux_sym_7528 p H a φ x G → aux_sym_1456 p H μ Λ G ∧ (∀ d : Derivation ℤ A A, derivationRingHomSumDef H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, aux_sym_7528 p H a φ x' G' → aux_sym_6522 H a (Ideal.span {(p : A)}) x x' Y → AuxNs4985 φ G G' Y

end aux_sym_6671.aux_sym_4504.aux_sym_6424
