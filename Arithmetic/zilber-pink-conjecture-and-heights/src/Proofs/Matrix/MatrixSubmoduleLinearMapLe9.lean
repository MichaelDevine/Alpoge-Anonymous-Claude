import Proofs.Matrix.MatrixLinearMapLocalRing
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
variable {ν ρ : Fin l → ℤ} {Λ Λ' : AuxStruct24 l} {S : Set (Fin l → ℤ)} {g g' M : aux_sym_5046 n R} {y d : aux_sym_3583 n R} {w w' : auxDef_3015 l}

theorem Std.aux_lem_12184 (σ : Std H) (Λ ρ ν) : ∃ ω ∈ aux_sym_1475 H Λ, ∀ v, AuxNs11 H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : Fin n × Fin n => H.wt p.1 ⬝ᵥ ρ * H.wt p.2 ⬝ᵥ ν
  obtain ⟨_, ⟨ω, h, rfl⟩, aux_sym_4537⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ ω ∈ aux_sym_1475 H Λ, ∑ a, H.wt a ⬝ᵥ ρ * ω (H.wt a) ⬝ᵥ ν = z)
    ⟨∑ _a : Fin n, M, by
      rintro _ ⟨ω, h, rfl⟩
      exact Finset.sum_le_sum fun a _ => by obtain ⟨b, e⟩ := (σ.aux_mem_lem_99 h).1 _ ⟨a, rfl⟩; exact e ▸ hM (a, b)⟩ ⟨_, 1, one_mem _, rfl⟩
  refine ⟨ω, h, fun v p => ?_⟩
  obtain ⟨i, rfl⟩ := p.1
  obtain ⟨j, m, μ, c⟩ := σ.aux_lem_22895 p.aux_sym_82
  have := aux_sym_4537 _ ⟨_, mul_mem h (aux_sym_5287 c p.2.1), rfl⟩
  simp only [Module.End.mul_apply, aux_eq_lem_4051, map_sub, map_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, mul_comm (_ ⬝ᵥ ρ) (_ ⬝ᵥ μ), sub_le_self_iff] at this
  exact (mul_nonneg_iff_of_pos_left (by have := c.aux_sym_7140 ρ; have := mul_pos c.aux_sym_233 p.2.2; omega)).1 this
theorem Std.aux_eq_lem_16246 (σ : Std H) (h : ∀ b, w (H.wt b) = w' (H.wt b)) : w = w' := AddEquiv.ext fun v => by
  rw [pi_eq_sum_univ' v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by obtain ⟨b, e⟩ := σ.base.1 k; rw [map_zsmul, map_zsmul, ← e, h]
theorem Std.aux_eq_lem_10311 (σ : Std H) (hy : y ∈ submoduleDef_96 H R {0}) : ∃ t, ad H.L R y = aux_sym_92 H t := by
  choose s hs using σ.base.1
  refine ⟨fun k => ∑ i, y i * H.L.c i (s k) (s k), (sum_eq_lem_816 hy).trans (congrArg _ (funext fun a => ?_))⟩
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (em (H.wt i = 0)).elim (fun f => ?_) fun f => by simp [hy i f]
  obtain ⟨t, ht⟩ := σ.aux_sym_378 (y := Pi.single i 1) (aux_mem_lem_393 (S := {0}) f)
  have e : ∀ a, (H.L.c i a a : ℝ) = ∑ k, H.wt a k * t k := fun a => by simpa [aux_sym_7816, aux_sym_92, dotProduct] using congrFun₂ ht a a
  rw [show H.L.c i a a = ∑ k, H.wt a k * H.L.c i (s k) (s k) from Int.cast_injective (α := ℝ) (by simp [e, hs, Pi.single_apply])]
  simp [Finset.mul_sum, mul_left_comm]
theorem aux_mem_lem_2386 (δ : AuxNs1249 H R) (hm : aux_sym_10576 H.L g) (e : g * g' = 1) (h : aux_sym_87 H w g) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b))
    (hΛ : ∀ b, H.wt b ∈ Λ → w (H.wt b) ∈ Λ') {k} (hk : k ∈ G H Λ ⊤) : g * k * g' ∈ G H Λ' ⊤ :=
  have e' := mul_eq_one_comm.1 e
  have q : ∀ a b, g * a * g' * (g * b * g') = g * (a * b) * g' := fun a b => by simp only [mul_assoc, ← mul_assoc g' g, e', one_mul]
  aux_sym_10.aux_lem_28196 (P := fun k => g * k * g' ∈ G H Λ' ⊤) (fun u _ => aux_lem_7219 (δ.tor ((hm.mul (aux_sym_10.aux_lem_24200 u)).mul (hm.aux_decl_130 e))
      ((q _ _).trans (by rw [aux_sym_10.aux_eq_lem_13438, mul_one, e])) (fun a b f => (h.mul (aux_sym_10.aux_lem_4425 (aux_sym_10.aux_sym_10577 u))).mul (h.aux_decl_130 e) a b
        (by simpa [sub_eq_zero] using f)) fun _ => trivial))
    (fun i a b c _ => by
      obtain ⟨j, f⟩ := hw i
      rw [h.conj hm a f, mul_assoc, e, mul_one]
      exact aux_mem_lem_2281 (f ▸ (map_ne_zero_iff w w.injective).2 a) (f ▸ hΛ i b) trivial) (fun a b c d => q a b ▸ mul_mem c d) hk
theorem aux_mem_lem_1163 (h : M - diagonal d ∈ AuxStruct242 H R (aux_sym_10112 ρ)) (k : ℕ) : M ^ k - diagonal d ^ k ∈ AuxStruct242 H R (aux_sym_10112 ρ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M ^ (k + 1) - diagonal d ^ (k + 1) = (M ^ k - diagonal d ^ k) * (M - diagonal d) + (M ^ k - diagonal d ^ k) * diagonal d +
      diagonal d ^ k * (M - diagonal d) by rw [pow_succ, pow_succ]; noncomm_ring]
    exact add_mem (add_mem (aux_mem_lem_1909 ih h fun v a w b => (add_pos a b).trans_eq (add_dotProduct v w ρ).symm)
      (aux_mem_lem_1909 ih (aux_mem_lem_911 (S := {0}) rfl d) (by rintro v a _ rfl; rwa [add_zero])))
      (aux_mem_lem_1909 (diagonal_pow d k ▸ aux_mem_lem_911 (S := {0}) rfl _) h (by rintro _ rfl v a; rwa [zero_add]))
theorem aux_sym_5936 (h : M ∈ AuxStruct242 H R (aux_sym_10112 ρ)) : IsNilpotent M := by
  have h0 : M ∈ AuxStruct242 H R (aux_sym_326 Set.univ ρ 0) := aux_sym_449 h fun _ a => ⟨trivial, a⟩
  have : ∀ k, M ^ (k + 1) ∈ AuxStruct242 H R (aux_sym_326 Set.univ ρ k) := fun k => by
    induction k with
    | zero => rwa [zero_add, pow_one]
    | succ k ih => rw [pow_succ]; exact aux_lem_5778 (S := Set.univ) (j := k) (k := 0) (fun _ _ _ _ => trivial) ih h0
  obtain ⟨k, hk⟩ := Finite.exists_le fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ρ).toNat
  exact ⟨k + 1, Matrix.ext fun a b => this k a b fun c => c.2.not_ge (Int.toNat_le.1 (hk (a, b)))⟩
theorem aux_mem_lem_2461 (r : aux_sym_7723 H ⊤ ρ) (hy : y ∈ submoduleDef_96 H R (aux_sym_10149 ρ)) : ∃ h ∈ submoduleDef_96 H R {0}, y - h ∈ submoduleDef_96 H R (aux_sym_10112 ρ) := by
  obtain ⟨v, a, b, c⟩ := aux_mem_lem_1090 (H := H) {0} y
  refine ⟨v, a, neg_sub v y ▸ neg_mem fun i f => (em (H.wt i = 0)).elim (fun e => b i (not_not.2 e)) fun e => ?_⟩
  exact sub_mem (c _ hy) hy i fun t => f (lt_of_le_of_ne t (r i e trivial).symm : 0 < H.wt i ⬝ᵥ ρ)
theorem AuxStruct77.aux_mem_lem_2504 [IsReduced R] (γ : AuxStruct77 H R) (r : aux_sym_7723 H ⊤ ρ) (hy : y ∈ submoduleDef_96 H R (aux_sym_10149 ρ)) (h : IsNilpotent (ad H.L R y)) : y ∈ submoduleDef_96 H R (aux_sym_10112 ρ) := by
  obtain ⟨v, a, b⟩ := aux_mem_lem_2461 r hy
  obtain ⟨k, hk⟩ := h
  have := aux_sym_3170 b
  rw [aux_sym_6328, sum_eq_lem_816 a] at this
  rwa [γ.inj ((sum_eq_lem_816 a).trans (diagonal_eq_zero.2 (funext fun s => IsNilpotent.eq_zero ⟨k, by
    simpa [hk, diagonal_pow] using aux_mem_lem_1163 this k s s (by simp [aux_sym_10112])⟩))), sub_zero] at b
theorem AuxStruct77.aux_eq_zero_lem_24 [IsReduced R] (γ : AuxStruct77 H R) (hy : y ∈ submoduleDef_96 H R {0}) (h : IsNilpotent (ad H.L R y)) : y = 0 :=
  γ.inj ((sum_eq_lem_816 hy).trans (diagonal_eq_zero.2 (funext fun s => IsNilpotent.eq_zero (h.imp fun k hk => by
    simpa [sum_eq_lem_816 hy, diagonal_pow] using congrFun₂ hk s s))))
theorem AuxStruct77.aux_sym_8686 (γ : AuxStruct77 H R) (h : ∀ a, -H.wt a ∉ S → (aux_sym_6671.aux_sym_9261 H.L R *ᵥ y) a = 0) : y ∈ submoduleDef_96 H R S := by
  obtain ⟨v, v1, v2, -⟩ := aux_mem_lem_1090 (H := H) S y
  rwa [← sub_eq_zero.1 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.aux_sym_9261) (a₂ := 0) (funext fun a => ?_) : v - y = 0)]
  rw [mulVec_zero, Pi.zero_apply]
  exact (em _).elim (fun f => aux_sym_4640 v2 (not_not.2 f)) fun f => by rw [mulVec_sub, Pi.sub_apply, aux_sym_4640 v1 f, h a f, sub_zero]
theorem aux_sym_8819 (hm : aux_sym_10576 H.L g) (e : g * g' = 1) (v y : aux_sym_3583 n R) : (g *ᵥ v) ⬝ᵥ aux_sym_9261 H.L R *ᵥ y = v ⬝ᵥ aux_sym_9261 H.L R *ᵥ g' *ᵥ y := by
  conv_rhs => rw [← hm.aux_sym_9261 e, mulVec_mulVec, mul_assoc, e, mul_one, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem aux_sym_5946 (hm : aux_sym_10576 H.L g) (e : g * g' = 1) (h : IsNilpotent (ad H.L R y)) : IsNilpotent (ad H.L R (g *ᵥ y)) :=
  h.imp fun k hk => by rw [← mul_one (_ ^ k), ← e, ← mul_assoc, ← (SemiconjBy.pow_right (hm y) k).eq, hk, mul_zero, zero_mul]
variable (H R) in
def aux_sym_1905 : Prop := ∀ (f : Fin l → Fin n) a b k, (H.wt a - H.wt b ᵥ* of fun j => H.wt (f j)) k ≠ 0 →
  IsUnit (((H.wt a - H.wt b ᵥ* of fun j => H.wt (f j)) k : ℤ) : R)
theorem aux_lem_14711 : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → aux_sym_1905 H R :=
  (Finite.exists_le fun p : (Fin l → Fin n) × Fin n × Fin n × Fin l =>
    ((H.wt p.2.1 - H.wt p.2.2.1 ᵥ* of fun j => H.wt (p.1 j)) p.2.2.2).natAbs).imp fun _ h _ e _ _ u f a b k z =>
      aux_sym_9398 u z ((h (f, a, b, k)).trans e)

variable {k : Type} [Field k] {g g' : aux_sym_5046 n k}
theorem AuxStruct77.aux_lem_21012 (γ : AuxStruct77 H k) {W : Submodule k (aux_sym_3583 n k)} {y} (h : ∀ v, (∀ w ∈ W, w ⬝ᵥ aux_sym_6671.aux_sym_9261 H.L k *ᵥ v = 0) → y ⬝ᵥ aux_sym_6671.aux_sym_9261 H.L k *ᵥ v = 0) :
    y ∈ W := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W y).1 fun f hf => by
  obtain ⟨v, aux_sym_6589⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 γ.aux_sym_9261) fun i => f (Pi.single i 1)
  have : ∀ w, w ⬝ᵥ aux_sym_6671.aux_sym_9261 H.L k *ᵥ v = f w := fun w => by
    conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
    simp only [aux_sym_6589, dotProduct, map_smul, smul_eq_mul]
  exact this y ▸ h v fun w a => (this w).trans ((Submodule.mem_dualAnnihilator f).1 hf w a)
theorem aux_sym_8465.matrix_ne_zero_lem_8 (γ : aux_sym_8465 H k) (μ : aux_sym_1905 H k) (hm : aux_sym_10576 H.L g) (e : g * g' = 1) (p : g' ∈ aux_sym_7328 H k {0}) :
    ∃ V : Matrix (Fin l) (Fin l) ℤ, ∀ a b, g a b ≠ 0 → H.wt a = H.wt b ᵥ* V := by
  choose s hs using γ.aux_sym_8325.base.1
  choose f hf using fun j => aux_sym_10.aux_ne_zero_lem_562 e (s j)
  refine ⟨of fun j => H.wt (f j), fun a b h => sub_eq_zero.1 (funext fun i => by_contra fun z => (μ f a b i z).ne_zero ?_)⟩
  obtain ⟨y, hy⟩ := γ.aux_decl_300 (aux_eq_lem_6703 (Pi.single i 1))
  obtain ⟨t, ht⟩ := γ.aux_sym_8325.aux_eq_lem_10311 (p y fun _ => γ.aux_decl_429 (hy ▸ aux_mem_lem_1427 _))
  have q : ∀ a b, g a b ≠ 0 → (H.wt a i : k) = ∑ j, H.wt b j * t j := fun a b h => mul_left_cancel₀ h (by
    have := congrFun₂ (hm (g' *ᵥ y)) a b
    rw [mulVec_mulVec, e, one_mulVec, ← hy, ht, aux_sym_92, aux_sym_92, mul_diagonal, diagonal_mul, dotProduct_single_one] at this
    exact (mul_comm _ _).trans this.symm)
  simp [vecMul, dotProduct, q a b h, q _ _ (hf _), hs, Pi.single_apply]
theorem aux_sym_8465.aux_sym_176 (γ : aux_sym_8465 H k) (μ : aux_sym_1905 H k) (hm : aux_sym_10576 H.L g) (e : g * g' = 1) (p : g ∈ aux_sym_7328 H k {0}) (p' : g' ∈ aux_sym_7328 H k {0}) : ∃ w, aux_sym_87 H w g := by
  obtain ⟨V, h⟩ := γ.matrix_ne_zero_lem_8 μ hm e p'
  obtain ⟨V', h'⟩ := γ.matrix_ne_zero_lem_8 μ (hm.aux_decl_130 e) (mul_eq_one_comm.1 e) p
  have v : V' * V = 1 := Matrix.ext fun i j => by
    obtain ⟨a, ha⟩ := γ.aux_sym_8325.base.1 i
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.mul_apply.symm.trans (congrFun₂ e a a)).trans_ne (by simp))
    have := h a b (left_ne_zero_of_mul hb)
    rw [h' b a (right_ne_zero_of_mul hb), vecMul_vecMul, ha, single_one_vecMul] at this
    exact (congrFun this j).symm.trans (by simp [Pi.single_apply, one_apply, eq_comm])
  exact ⟨⟨⟨(· ᵥ* V), (· ᵥ* V'), fun a => by simp [mul_eq_one_comm.1 v], fun a => by simp [v]⟩, fun a b => add_vecMul V a b⟩,
    fun a b f => by_contra fun z => f (h a b z)⟩
theorem AuxStruct77.mem_of_submodule_lem_72 (γ : AuxStruct77 H k) (r : aux_sym_7723 H ⊤ ρ) {Q P : Submodule k (aux_sym_3583 n k)} (aux_sym_1545 : ∀ z ∈ Q, IsNilpotent (ad H.L k z))
    (o' : ∀ v, (∀ w ∈ Q, w ⬝ᵥ aux_sym_6671.aux_sym_9261 H.L k *ᵥ v = 0) → v ∈ P) {h} (h0 : h ∈ submoduleDef_96 H k {0}) : ∃ y, y - h ∈ submoduleDef_96 H k (aux_sym_10112 ρ) ∧ y ∈ P := by
  have o : ∀ v, (∀ w ∈ submoduleDef_96 H k (aux_sym_10112 ρ), w ⬝ᵥ aux_sym_6671.aux_sym_9261 H.L k *ᵥ v = 0) → v ∈ submoduleDef_96 H k (aux_sym_10149 ρ) := fun v a => γ.aux_sym_8686 fun b c => by
    simpa using a _ (aux_mem_lem_393 (b := b) (by simpa [aux_sym_10149, aux_sym_10112] using c))
  obtain ⟨z, a, y, b, c⟩ := Submodule.mem_sup.1 (γ.aux_lem_21012 (y := h) (W := submoduleDef_96 H k (aux_sym_10112 ρ) ⊔ submoduleDef_96 H k (aux_sym_10149 ρ) ⊓ P) fun v aux_sym_6589 => by
      obtain ⟨p, p1, q, aux_sym_1323, rfl⟩ := Submodule.mem_sup.1 (γ.aux_lem_21012 (y := v) (W := submoduleDef_96 H k (aux_sym_10112 ρ) ⊔ Q)
        fun t ht => (aux_eq_lem_3627 _ _).trans (aux_sym_6589 t (Submodule.mem_sup_right ⟨o t fun w a => ht w (Submodule.mem_sup_left a),
          o' _ fun w a => ht _ (Submodule.mem_sup_right a)⟩)))
      have p2 : p ∈ submoduleDef_96 H k (aux_sym_10149 ρ) := fun i a => p1 i fun b => a (le_of_lt b : 0 ≤ H.wt i ⬝ᵥ ρ)
      have := add_mem p1 (γ.aux_mem_lem_2504 r ((add_mem_cancel_left p2).1
        (o _ fun w a => aux_sym_6589 w (Submodule.mem_sup_left a))) (aux_sym_1545 q aux_sym_1323))
      exact Finset.sum_eq_zero fun a _ => (em (H.wt a = 0)).elim (fun c => mul_eq_zero_of_right _ (aux_sym_4640 this (by simp [c, aux_sym_10112])))
        fun c => mul_eq_zero_of_left (h0 a c) _)
  exact ⟨y, by rw [← c, sub_add_cancel_right]; exact neg_mem a, b.2⟩
theorem AuxStruct77.aux_sym_182 (γ : AuxStruct77 H k) (r : aux_sym_7723 H ⊤ ρ) (hm : aux_sym_10576 H.L g) (e : g * g' = 1) {h} (h0 : h ∈ submoduleDef_96 H k {0}) :
    ∃ y, y - h ∈ submoduleDef_96 H k (aux_sym_10112 ρ) ∧ g' *ᵥ y ∈ submoduleDef_96 H k (aux_sym_10149 ρ) :=
  γ.mem_of_submodule_lem_72 r (Q := (submoduleDef_96 H k (aux_sym_10112 ρ)).map g.mulVecLin) (P := (submoduleDef_96 H k (aux_sym_10149 ρ)).comap g'.mulVecLin)
    (by rintro _ ⟨q, a, rfl⟩; exact aux_sym_5946 hm e (aux_sym_5936 (aux_sym_3170 a))) (fun v a => γ.aux_sym_8686 fun b c => by
      rw [← single_one_dotProduct b (_ *ᵥ _)]
      exact (aux_sym_8819 hm e _ v).symm.trans (a _ ⟨_, aux_mem_lem_393 (b := b) (by simpa [aux_sym_10149, aux_sym_10112] using c), rfl⟩)) h0
theorem aux_sym_8465.aux_mem_lem_2332 (γ : aux_sym_8465 H k) (μ : aux_sym_1905 H k) (r : aux_sym_7723 H ⊤ ρ) (hm : aux_sym_10576 H.L g) (e : g * g' = 1) (p : g' ∈ aux_sym_7328 H k Λ)
    (p' : g' ∈ aux_sym_7328 H k (Λ : Set _)ᶜ) : ∃ u ∈ aux_sym_10408 H Λ ⊤ ρ, ∃ u' ∈ aux_sym_10408 H Λ ⊤ ρ, ∃ w, aux_sym_87 H w (u * g * u') := by
  obtain ⟨h, d, hd, h0, d1, -⟩ := γ.aux_decl_305
  obtain ⟨aux_sym_3129, x1, aux_sym_9368⟩ := γ.aux_sym_182 r hm e h0
  obtain ⟨y, aux_sym_9616, aux_sym_647, -⟩ := aux_mem_lem_1090 (H := H) Λ aux_sym_3129
  have z0 : ∀ {h : aux_sym_3583 n k}, h ∈ submoduleDef_96 H k {0} → h ∈ submoduleDef_96 H k Λ := fun a b c => a b fun f => c (f ▸ zero_mem Λ)
  have aux_sym_9215 := p y aux_sym_9616
  have y2 : g' *ᵥ y ∈ submoduleDef_96 H k (aux_sym_10149 ρ) := fun a f => (em (H.wt a ∈ Λ)).elim (fun t => by
    rw [← sub_add_cancel y aux_sym_3129, mulVec_add, Pi.add_apply, aux_sym_9368 a f, p' _ aux_sym_647 a (not_not.2 t), add_zero]) (aux_sym_9215 a)
  obtain ⟨u, u1, aux_sym_8753⟩ := γ.aux_sym_4255 (Λ := Λ) (ν := ρ) (y := y) hd h0 (fun a f => d1 a (aux_ne_zero_lem_181 f)) fun a f => (em (H.wt a ∈ Λ)).elim (fun t => by
    rw [← sub_add_sub_cancel y aux_sym_3129, Pi.add_apply, x1 a fun b => f ⟨t, b⟩, aux_sym_647 a (not_not.2 t), add_zero]) (sub_mem aux_sym_9616 (z0 h0) a)
  obtain ⟨u', aux_sym_10939, u4, h_step_45198⟩ := γ.aux_lem_11867 u1
  have m1 := (γ.aux_sym_2245.1 u1).1.mul hm
  have e1 := aux_sym_10.aux_eq_lem_16063 u4 e
  have h_step_28263 : (u * g) *ᵥ g' *ᵥ y = h := by rw [mulVec_mulVec, mul_assoc, e, mul_one, aux_sym_8753]
  generalize g' *ᵥ y = y at y2 h_step_28263 aux_sym_9215
  obtain ⟨h', a1, a2⟩ := aux_mem_lem_2461 r y2
  obtain ⟨t, ht⟩ := γ.aux_sym_8325.aux_eq_lem_10311 a1
  have d2 : ∀ a, 0 < H.wt a ⬝ᵥ ρ → IsUnit ((fun j => (H.wt a j : k)) ⬝ᵥ t) := fun a f => by
    have st : ∀ v ∈ submoduleDef_96 H k {v | H.wt a ⬝ᵥ ρ ≤ v ⬝ᵥ ρ}, (ad H.L k y).mulVecLin v ∈ submoduleDef_96 H k {v | H.wt a ⬝ᵥ ρ ≤ v ⬝ᵥ ρ} := fun v b =>
      aux_sym_3569 (aux_sym_3170 y2) b fun p c q f => (le_add_of_nonneg_of_le c f).trans_eq (add_dotProduct p q ρ).symm
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H.L k y).mulVecLin.restrict st)).2
      fun v z => Subtype.ext (by
        have aux_sym_7014 := m1.aux_sym_1028 y v
        rw [show ad H.L k y *ᵥ v.1 = 0 from congrArg Subtype.val z, mulVec_zero, h_step_28263, hd] at aux_sym_7014
        have aux_sym_619 : (u * g) *ᵥ v.1 ∈ submoduleDef_96 H k {0} := fun b c => (d1 b c).mul_right_eq_zero.1 ((mulVec_diagonal _ _ b).symm.trans (congrFun aux_sym_7014 b).symm)
        have aux_sym_2634 := γ.aux_eq_zero_lem_24 aux_sym_619 (aux_sym_5946 m1 e1 (aux_sym_5936 (ρ := ρ) (aux_sym_3170 fun b c => v.2 b fun p => c (f.trans_le p))))
        rw [← one_mulVec v.1, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, aux_sym_2634, mulVec_zero]; rfl)) ⟨_, aux_mem_lem_393 (b := a) (le_refl (H.wt a ⬝ᵥ ρ))⟩
    have := aux_sym_3569 (S'' := {v | H.wt a ⬝ᵥ ρ < v ⬝ᵥ ρ}) (aux_sym_3170 a2) v1
      (fun p c q f => (lt_add_of_pos_of_le c f).trans_eq (add_dotProduct p q ρ).symm) a (lt_irrefl (H.wt a ⬝ᵥ ρ))
    rw [aux_sym_6328, sub_mulVec, show ad H.L k y *ᵥ v = Pi.single a 1 from congrArg Subtype.val v2, ht, aux_sym_92, Pi.sub_apply, mulVec_diagonal,
      Pi.single_eq_same, sub_eq_zero] at this
    exact IsUnit.of_mul_eq_one _ this.symm
  obtain ⟨v, v1, v2⟩ := γ.aux_sym_4255 (Λ := Λ) (ν := ρ) (y := y) ht a1 (fun a f => d2 a f.2) fun a f =>
    (em (H.wt a ∈ Λ)).elim (fun t => a2 a fun b => f ⟨t, b⟩) (sub_mem aux_sym_9215 (z0 a1) a)
  obtain ⟨v', v3, aux_sym_5719, aux_sym_3314⟩ := γ.aux_lem_11867 v1
  have aux_sym_1112 := m1.mul (γ.aux_sym_2245.1 v3).1
  have e2 := aux_sym_10.aux_eq_lem_16063 e1 aux_sym_3314
  have q := aux_sym_1112 h'
  rw [← v2, mulVec_mulVec, mul_assoc _ v' v, aux_sym_3314, mul_one, h_step_28263, v2, ht, hd, aux_sym_92] at q
  have q' := congrArg (fun M => v * (g' * u') * M * (v * (g' * u'))) q
  simp only [← mul_assoc (v * (g' * u')) (u * g * v'), mul_eq_one_comm.1 e2, one_mul] at q'
  rw [mul_assoc _ (diagonal d * _), mul_assoc (diagonal d), e2, mul_one] at q'
  have d0 : ∀ a, H.wt a = 0 → d a = 0 := fun a f => by
    obtain ⟨s, hs⟩ := γ.aux_sym_8325.aux_eq_lem_10311 h0
    simp [congrFun (diagonal_injective (hd.symm.trans hs)) a, f, dotProduct]
  refine ⟨u, u1, v', v3, γ.aux_sym_176 μ aux_sym_1112 e2 (aux_iff_lem_2092.2 fun a b p f => (d1 a p).mul_right_eq_zero.1 ?_) (aux_iff_lem_2092.2 fun a b p f => ?_)⟩
  · simpa [show H.wt b = 0 from f, dotProduct, -mul_eq_zero] using (congrFun₂ q a b).symm
  · have := congrFun₂ q' a b
    rw [mul_diagonal, diagonal_mul, d0 b f, mul_zero] at this
    refine (IsUnit.mul_right_eq_zero ?_).1 this
    obtain ⟨j, _, _, c⟩ := γ.aux_sym_8325.aux_lem_22895 p
    exact (r a p trivial).lt_or_gt.elim (fun z => by simpa [c.aux_sym_191, dotProduct] using d2 j (by simpa [c.aux_sym_191] using z)) (d2 a)
theorem aux_sym_8465.aux_mem_lem_1045 (γ : aux_sym_8465 H k) (δ : AuxNs1249 H k) (hg : g ∈ G H Λ ⊤) (h : aux_sym_87 H w g) : aux_sym_261 w ∈ aux_sym_1475 H Λ := by
  obtain ⟨u, a, s, ⟨b, w', c, d⟩, u', f, e⟩ := γ.aux_eq_lem_9023 (aux_sym_10.aux_sym_6287 γ.aux_sym_8325) (aux_sym_10.aux_sym_6287 γ.aux_sym_8325) hg
  obtain ⟨v, v1, -, v2⟩ := γ.aux_lem_11867 a
  obtain rfl := δ.aux_sym_1626 (γ.aux_le_lem_5300 hg).1 (by simpa only [map_zero] using h.aux_sym_1814 0) b c v1 f (by rw [e, ← mul_assoc, ← mul_assoc, v2, one_mul])
  rwa [γ.aux_sym_8325.aux_eq_lem_16246 (w := w) (w' := w') fun b => ?_]
  obtain ⟨a, ha⟩ := aux_sym_10.aux_ne_zero_lem_562 (γ.aux_lem_3476 hg).choose_spec.2.1 b
  exact (not_not.1 (mt (h a b) ha)).symm.trans (not_not.1 (mt (c a b) ha))

end aux_sym_6671.aux_sym_5566
