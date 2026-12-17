import Proofs.WittVector.WittZmodPrime2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

section Blocks
open aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Dg : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : AuxNs149 p (aux_sym_9676 U) lam)
include ok

private theorem aux_lem_17748 {m : ℕ} (ι : ℕ ↪ ℕ) (g : aux_sym_1256.auxDef_4947) {a : aux_sym_7019 p m} (ha : auxDef_11798 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 a i) = S.G (aux_sym_9676 U) (m + 1) i (aux_decl_574 g (aux_sym_4243 ι a)) := by
  rw [S.aux_eq_lem_9022 (aux_lem_21026 a i), S.aux_eq_lem_15536 ok.pf ha hi, (S.aux_sym_10068 ok.pf hi).eqv g _ (aux_lem_10788 ha)]

private theorem aux_eq_zero_lem_690 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : aux_sym_10453 p m} {N' : aux_sym_10453 p m'}
    (hN : AuxNs3625 N) (hN' : AuxNs3625 N') : aux_sym_6129 (S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (S.aux_sym_10683 (aux_sym_9676 U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.aux_exists_lem_338 ok hN
  let ⟨_, _, aux_sym_10396⟩ := S.aux_exists_lem_338 ok hN'
  aux_sym_1256.eq_zero_of_finset_lem_24 (aux_lem_23406 h _ _ _ _) (S.aux_exists_lem_338 ok hN).1 on aux_sym_10396

variable [NeZero p]

private theorem of_zmod_lem_25 {m n : ℕ} (hm : m < n) {L : aux_sym_1797 → ZMod (p ^ n)} (hL : AuxNs2909 fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (aux_sym_9676 U) (m + 1) (i + 1) (aux_sym_1256.aux_sym_27 p (m + 1) ∘ L) =
      S.aux_sym_113 (aux_sym_9676 U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.aux_lem_3686 ok.pf hL, ← S.aux_eq_lem_2411 (Nat.succ_le_succ hi) hm]

private def zmodDef_225 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : AuxNs2909 fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : aux_sym_1256.auxDef_4947)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, aux_decl_574 g (aux_sym_1256.aux_sym_271 (p ^ (j β + 1)) (ι β (Bool.toNat b))) = aux_sym_1256.aux_sym_27 p (j β + 1) ∘ E (β, b))
    (Ω : σ → aux_sym_3844.{0} (aux_sym_7932 p)) (X : ∀ β, AuxNs2134 (j β) (Ω β) (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)))
    (φ : ∀ β, (Ω β).toAuxStruct26.Hom W.M.toAuxStruct26) (hφ : ∀ β, aux_sym_3844.AuxNs2400 (φ β))
    (e : ∀ β N, AuxNs3625 N → aux_sym_3844.aux_decl_926 (φ β) (hφ β Unit) ((X β).ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam (ι β) N) :
    AuxNs338 (S.aux_sym_113 (aux_sym_9676 U) n) (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) j E :=
  have val : ∀ β N, AuxNs3625 N → aux_sym_3844.aux_decl_926 ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.fld_1840 g)) Unit) ((X β).ζ N) =
      g • S.aux_sym_10683 (aux_sym_9676 U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), aux_sym_6360 := fun β => (hφ β).comp (W.fld_1840 g)
    aux_sym_8686 := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', aux_sym_5245]
      exact aux_eq_zero_lem_690 S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    zmod_fld_4 := fun β y i hi => by
      rw [val β _ (.inl (aux_lem_21026 _ _)), aux_lem_17748 S ok _ g (of_zmod_lem_17 _) (Nat.succ_le_succ hi),
        ← of_zmod_lem_25 S ok (hj β) (of_zmod_lem_224 hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [aux_sym_4243, aux_lem_32335, aux_eq_lem_4425, finsupp_eq_lem_8, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        aux_sym_1256.aux_sym_3771 (hj β), aux_sym_1256.aux_sym_6601 (hj β), Z, X]
    aux_sym_10197 := fun β i hi => by
      rw [val β _ (.inl (aux_lem_21026 _ _)), aux_lem_17748 S ok _ g aux_lem_16165 (Nat.succ_le_succ hi),
        ← of_zmod_lem_25 S ok (hj β) (aux_lem_27515 hE β) hi, aux_sym_4243, finsupp_eq_lem_8, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem aux_lem_6330 (z : AuxNs265 p) : AuxNs564 (matrixDef_132 z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixDef_132] at this

private theorem aux_lem_14849 {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : AuxNs265 p) :
    AuxNs564 (matrixDef_179 β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [matrixDef_179] at this

private def aux_sym_357 {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem aux_eq_lem_16020 {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : AuxNs265 p) :
    matrixDef_132 z * (aux_sym_357 β).map (Int.cast : ℤ → AuxNs265 p) = matrixDef_179 β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, matrixDef_132, matrixDef_179, aux_sym_357, h]

private theorem sum_eq_lem_554 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ) (Z : σ × Bool → aux_sym_1797 → ZMod q)
    (b : Bool) (ω : aux_sym_1797) : ∑ α, ((aux_sym_357 β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [aux_sym_357]

end Action

theorem aux_lem_7692 : auxDef_11086 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree aux_sym_6569 ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := aux_lem_24768 hj hE
  choose Ω X φ hφ e using fun β => S.aux_eq_lem_5389 hU hI ok (j β) (ι β)
  refine ⟨zmodDef_225 S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨aux_sym_444, h_step_26704⟩ := full (j β)
  obtain ⟨c, hc⟩ := aux_sym_6569 (j β) aux_sym_444 (ι β) (Ω β) (X β) (φ β) (hφ β) h_step_26704 (e β) z
  have aux_sym_5944 : AuxNs2909 fun ω α => aux_sym_1256.aux_sym_27 p (j β + 1) (E α ω) := of_zmod_lem_24 hE fun _ => hj β
  have h_step_16059 : AuxNs2909 fun ω b => aux_sym_1256.aux_sym_27 p (j β + 1) (E (β, b) ω) :=
    aux_sym_5944.comp (aux_sym_1256.aux_lem_30302 (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have h_step_16316 : ∀ b ω, zmodDef_166 (aux_sym_4243 (ι β) (aux_sym_253 0 : aux_sym_7019 p (j β))) (aux_sym_4243 (ι β) (aux_sym_253 1 : aux_sym_7019 p (j β))) 0 b (g.1.symm ω) =
      aux_sym_1256.aux_sym_27 p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [zmodDef_166, aux_sym_4243, aux_sym_1256.finsupp_eq_lem_8] using this
  have hV0 : AuxNs2909 fun ω b => zmodDef_166 (aux_sym_4243 (ι β) (aux_sym_253 0 : aux_sym_7019 p (j β))) (aux_sym_4243 (ι β) (aux_sym_253 1 : aux_sym_7019 p (j β))) 0 b ω := by
    convert h_step_16059.aux_decl_574 g⁻¹ using 1
    funext ω b
    simp [← h_step_16316, Equiv.Perm.inv_def]
  have rhs : ξ E (matrixDef_179 β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • aux_sym_444 (zmodDef_166 (aux_sym_4243 (ι β) (aux_sym_253 0 : aux_sym_7019 p (j β))) (aux_sym_4243 (ι β) (aux_sym_253 1 : aux_sym_7019 p (j β))) 0) (matrixDef_132 z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (matrixDef_179 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (j β + 1) (E α ω)) (matrixDef_179 β z) (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ aux_sym_444 hξ h_step_26704 E (matrixDef_179 β z) hE (aux_lem_14849 β z) trivial).symm
      _ = aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (j β + 1) (E α ω)) (matrixDef_132 z * (aux_sym_357 β).map (Int.cast : ℤ → AuxNs265 p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [aux_eq_lem_16020]
      _ = aux_sym_444 (fun b ω => ∑ α, ((aux_sym_357 β b α : ℤ) : ZMod (p ^ (j β + 1))) * aux_sym_1256.aux_sym_27 p (j β + 1) (E α ω))
          (matrixDef_132 z) (Pi.single ((), Fin.last (j β)) 1) :=
          (h_step_26704.2.pull _ _ _ _ aux_sym_5944 (by convert h_step_16059 using 1; funext ω b; exact sum_eq_lem_554 β (fun α ω => aux_sym_1256.aux_sym_27 p (j β + 1) (E α ω)) b ω) (aux_lem_6330 z)).symm
      _ = aux_sym_444 (fun b => aux_decl_574 g (zmodDef_166 (aux_sym_4243 (ι β) (aux_sym_253 0 : aux_sym_7019 p (j β))) (aux_sym_4243 (ι β) (aux_sym_253 1 : aux_sym_7019 p (j β))) 0 b))
          (matrixDef_132 z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (sum_eq_lem_554 β (fun α ω => aux_sym_1256.aux_sym_27 p (j β + 1) (E α ω)) b ω).trans (h_step_16316 b ω).symm
      _ = _ := (h_step_26704.2.aux_sym_2144 _ _ _ g hV0 (aux_lem_6330 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have aux_sym_3679 := (aux_iff_lem_240 (W.fld_1840 g)).2 (hD x hx)
  rw [aux_eq_lem_3124 (W.fld_1840 g), eq_of_witt_lem_18 _ _ (W.fld_1840 g)] at aux_sym_3679
  beta_reduce
  rw [rhs]
  exact aux_sym_3679

end aux_sym_5167.aux_sym_10058.AuxNs4129
