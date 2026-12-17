import Proofs.Matrix.MatrixSubmoduleLinearMapDefs6
import Proofs.Matrix.MatrixFinrankSubmodule49
import Proofs.Matrix.MatrixDetComplex73
import Proofs.Matrix.MatrixNhdsFinset2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.R
open Matrix aux_sym_6671.Lie LieAlgebra Finset

theorem aux_lem_20919 : aux_sym_7671 := fun 𝔤 _ _ _ _ H r b 𝔥 red ne ⟨μ, m, m0⟩ aux_sym_1303 => by
  obtain ⟨κ, _, B, w, W⟩ := complex_exists_lem_5 b
  obtain ⟨R, rfl, va⟩ := aux_lem_3996 b B W.aux_sym_7358 W.tor W.inj (fun i => W.ex (aux_lem_3710 i)) (eq_of_complex_lem_22 b) fun _ => W.aux_lem_361
  have aux_sym_1814 := aux_sym_3842 b
  have aux_sym_6281 := fun x => aux_iff_lem_1647 (x := x) W.aux_sym_638 fun _ => W.ex
  have aux_sym_10039 : ∀ x ∈ aux_decl_114 b 𝔥, x ∈ R.T 𝔥 := fun x ⟨_, z, a, p⟩ => show R.aux_sym_3994 x ∈ 𝔥 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ x fun i =>
    smul_left_injective ℂ (b.sl2 i).e_ne_zero ((b.baseSupp_apply_smul_e i _).trans
      ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1
  have key : ∀ {N}, AuxNs2671 b.A N → ∀ i j, b.A i j = -1 → ∃ k, R.ω k ≠ 0 ∧ R.ω k ⬝ᵥ μ = 0 := fun aux_sym_6129 i j q => by
    obtain ⟨v, v1, v2⟩ : ∃ v, AuxNs153 b.A v ∧ v ⬝ᵥ μ = 0 := by
      by_contra! c
      have p := m.1 _ (aux_lem_1063 (aux_lem_3710 i) j)
      have := c _ (aux_lem_1063 (aux_lem_3710 i) j)
      have := c _ (aux_lem_3710 i); have := c _ (aux_lem_3710 j); have := aux_le_lem_8180 m.1 i; have := aux_le_lem_8180 m.1 j
      simp only [aux_eq_lem_14259, single_one_vecMul, row_apply, q, single_dotProduct, abs_le] at *
      omega
    obtain ⟨k, rfl⟩ := W.ex v1
    exact ⟨k, fun z => by simpa [z] using aux_sym_6129.aux_eq_lem_10346 v1, v2⟩
  have core := fun {N} (aux_sym_6129 : AuxNs2671 b.A N) i j q => aux_sym_9152.aux_sym_216 (R := R) red.1 (fun z a c => red.2.1 z a fun y k => by
    rw [← lie_skew, c y k, neg_zero]) (fun I _ s => (IsSimple.eq_bot_or_eq_top (⟨I, fun {x z} a => s x trivial z a⟩ : LieIdeal ℂ 𝔤)).imp
      (congrArg LieSubmodule.toSubmodule) fun z _ _ => z.ge trivial) ne ⟨aux_sym_10039 μ m, (aux_sym_6281 μ).2 m.1, m0⟩ (key aux_sym_6129 i j q).choose_spec
  have nm : ∀ {N}, AuxNs2671 b.A N → AuxStruct196 b.A (AuxNs153 b.A) := fun aux_sym_6129 => ⟨aux_sym_1814.two, aux_sym_6129.pos, ⟨aux_sym_6129.aux_eq_lem_10346, aux_sym_6129.aux_lem_5680⟩⟩
  have rc : ∀ P : (Fin r → ℤ) → Prop, (∀ i, P (Pi.single i 1)) → (∀ v i, P v → P (v - Pi.single i ((v ᵥ* b.A) i))) →
      ∀ v, AuxNs153 b.A v → P v := fun P a c v => aux_lem_25355 a c
  have is : ∀ {n} {M : Matrix (Fin n) (Fin n) ℤ}, Is b.A M → Mᵀ = M → ∃ e : Fin r ≃ Fin n, b.A = M.submatrix e e ∧
      #{k | R.ω k = 0} = n ∧ ∃ N, AuxNs2671 b.A N := fun ⟨e, q⟩ s =>
    have q' := (reindex e e).eq_symm_apply.2 q
    ⟨e, q', W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _)), aux_exists_lem_230 aux_sym_1814 (by rw [q']; exact congrArg (submatrix · e e) s)⟩
  obtain q | q | ⟨l, q⟩ := (aux_lem_26354 r b.A _ aux_sym_1814 (fun _ a => a.1) ⟨μ, m, m0⟩).resolve_left aux_sym_1303
  · obtain ⟨e, q, c, N, aux_sym_6129⟩ := is q (by decide)
    exact core aux_sym_6129 (e.symm 0) (e.symm 2) (by rw [q, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]; rfl) (.inl ⟨_, _,
      aux_sym_7337 aux_eq_lem_15450.1 e (by rw [← q]; exact nm aux_sym_6129) (by rw [← q]; exact rc) W.aux_sym_638 (fun _ => W.ex) W.inj c
      (.inl ⟨rfl, rfl, by rw [aux_eq_lem_15450.2]⟩)⟩)
  · obtain ⟨e, q, c, N, aux_sym_6129⟩ := is q (by decide)
    exact core aux_sym_6129 (e.symm 0) (e.symm 2) (by rw [q, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]; rfl) (.inl ⟨_, _,
      aux_sym_7337 aux_eq_lem_3302.1 e (by rw [← q]; exact nm aux_sym_6129) (by rw [← q]; exact rc) W.aux_sym_638 (fun _ => W.ex) W.inj c
      (.inr ⟨rfl, rfl, by rw [aux_eq_lem_3302.2]⟩)⟩)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 + 3 := ⟨r - 4, by omega⟩
  obtain ⟨d, aux_sym_5846⟩ := aux_eq_lem_1329 (n + 1)
  generalize AuxNs6498 (n + 1) = M₀ at d aux_sym_5846
  obtain ⟨e, q, -, N, aux_sym_6129⟩ := is q (by rw [d, transpose_mul, transpose_transpose])
  refine core aux_sym_6129 (e.symm 0) (e.symm 1) (by simp [q, CartanMatrix.D]) (.inr ?_)
  have q' : b.A = M₀.submatrix e id * (M₀.submatrix e id)ᵀ := by rw [q, d]; rfl
  have aux_sym_4032 : ∀ v, (v ∘ e) ᵥ* M₀.submatrix e id = v ᵥ* M₀ := fun v => by
    rw [submatrix_vecMul_equiv, Function.comp_assoc, e.self_comp_symm]; rfl
  obtain ⟨P, p1, p2, aux_sym_838, ⟨ϖ, aux_sym_2364, aux_sym_7726⟩, aux_sym_8279⟩ := aux_sym_4005 (M := M₀.submatrix e id) (ρ := AuxNs153 b.A) (O := aux_decl_482 b.A) (fun P ϖ m o a c => by
    rw [← q'] at c
    induction o with
    | z => exact a
    | s m i _ h => exact c m i h) (by rw [← q']; exact nm aux_sym_6129) 0 fun i j => let ⟨⟨v, a⟩, w, c⟩ := aux_sym_5846 i j
      ⟨⟨_, (aux_sym_4032 v).trans a⟩, _, (aux_sym_4032 w).trans c⟩
  have aux_sym_4542 : ∀ {ϖ}, ϖ ≠ 0 ∧ aux_sym_2850 (AuxNs153 b.A) ϖ → auxDef_6007 b.A ϖ := fun a => ⟨a.1, aux_sym_6129.sym.symm ▸ a.2⟩
  obtain ⟨x, x1, aux_sym_9368⟩ : ∃ x ∈ aux_decl_114 b 𝔥, ¬ AuxNs21 b.A _ x := by_contra fun c => aux_sym_1303 ⟨_, aux_sym_4542 aux_sym_838, fun x a => by_contra fun n => c ⟨x, a, n⟩⟩
  obtain ⟨x', aux_sym_9616, aux_sym_647⟩ : ∃ x ∈ aux_decl_114 b 𝔥, ¬ AuxNs21 b.A _ x := by_contra fun c => aux_sym_1303 ⟨_, aux_sym_4542 aux_sym_2364, fun x a => by_contra fun n => c ⟨x, a, n⟩⟩
  refine ⟨{x | x ∈ R.T 𝔥 ∧ aux_sym_10920 R.ω x ∧ Even (P 0 ⬝ᵥ x)}, fun _ a => a.1, ⟨x, ⟨aux_sym_10039 x x1, (aux_sym_6281 x).2 x1.1, (aux_sym_8279 x x1.1).1 aux_sym_9368⟩,
    fun z => aux_sym_9368 fun _ _ _ _ => by simp [z]⟩, fun _ a => a.2.1, fun v y ⟨e, f, t⟩ x a c => ⟨sub_mem a.1 (zsmul_mem t.aux_decl_359.1 _), c, ?_⟩,
    le_of_submodule_complex_lem_2 p1 (fun x a => ⟨a.1, (aux_sym_8279 x ((aux_sym_6281 x).1 a.2.1)).2 a.2.2⟩) (aux_sym_10039 x' aux_sym_9616) (aux_sym_7726 x' aux_sym_9616.1 aux_sym_647)⟩
  obtain ⟨s, ρ, s1, s2, aux_sym_7098⟩ := M.aux_lem_14020 𝔤 H _ b _ (aux_sym_4542 aux_sym_838)
  rw [dotProduct_sub, dotProduct_smul]
  refine a.2.2.sub (Even.mul_left (of_matrix_linear_map_lem_6 p1 p2 s2 (h := b.h) (fun v => ?_) (o := Pi.single ⟨0, (s1 0).2 .z⟩ 1) (by simp)
    (fun j => ?_) t.t) _)
  · rw [← q', va _ _ (sum_lem_104 (b := b) v), AddSubmonoidClass.coe_finset_sum]; rfl
  rw [← (b.sl2 j).lie_e_f, s2, (aux_sym_7098 j).2, (aux_sym_7098 j).1]
  refine (congrArg (· *ᵥ _) (M.complex_eq_lem_700 aux_sym_1814.two (fun m o i => (s1 _).2 (.s m i ((s1 _).1 o)))
    (fun m o => M.aux_sym_10323 (aux_sym_4542 aux_sym_838).2 ((s1 _).1 o)) j)).trans ?_
  rw [diagonal_mulVec_single, zero_vecMul, sub_zero, ← Pi.single_smul, smul_eq_mul]

end aux_sym_6671.LT.R
