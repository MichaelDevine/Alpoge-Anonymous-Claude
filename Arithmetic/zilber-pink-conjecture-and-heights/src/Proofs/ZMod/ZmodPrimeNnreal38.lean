module
public import Proofs.Submodule.SubmoduleZmodPrimeEq6
public import Proofs.Topology.PrimeEventuallyFilter9
public import Proofs.Submodule.SubmoduleZmodPrimeLe2
import Proofs.ZMod.ZmodPrimeFinset4

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 D) {U : Set ℝ}
  (hU : IsOpen U) (hI : U ⊆ aux_decl_165 p) {lam : ℝ≥0} (ok : AuxNs149 p (aux_sym_9676 U) lam)
namespace aux_sym_10109
include hU hI ok

theorem aux_lem_2810 (m : ℕ) (ι : ℕ ↪ ℕ) : AuxNs5396 m (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) (S.aux_sym_10683 (aux_sym_9676 U) lam ι) :=
  ⟨S.aux_lem_12830 ok, S.aux_lem_24436 ok, S.aux_lem_20461 ok, fun g => (S.aux_sym_363 hU hI ok g).1,
    fun g => (S.aux_sym_363 hU hI ok g).2⟩

theorem aux_eq_lem_5389 (m : ℕ) (ι : ℕ ↪ ℕ) :
    ∃ (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))) (φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26)
      (hφ : aux_sym_3844.AuxNs2400 φ),
      ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N :=
  AuxNs4096.aux_eq_lem_5389 (S.aux_lem_2810 hU hI ok m ι) (S.aux_sym_2250 ok) fun l _ hj => S.aux_lem_18324 ok l hj

omit hU hI in
private theorem aux_lem_17748 {m : ℕ} (ι : ℕ ↪ ℕ) (g : auxDef_4947) {a : aux_sym_7019 p m} (ha : auxDef_11798 a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 a i) = S.G (aux_sym_9676 U) (m + 1) i (aux_decl_574 g (aux_sym_4243 ι a)) := by
  rw [S.aux_eq_lem_9022 (aux_lem_21026 _ _), S.aux_eq_lem_15536 ok.pf ha hi]
  exact (S.aux_sym_10068 ok.pf hi).eqv g _ (aux_lem_10788 (ι := ι) ha)

omit hU hI in
private theorem aux_eq_zero_lem_690 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : aux_sym_10453 p m}
    {N' : aux_sym_10453 p m'} (hN : AuxNs3625 N) (hN' : AuxNs3625 N') :
    aux_sym_6129 (S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (S.aux_sym_10683 (aux_sym_9676 U) lam ι' N') = 0 := by
  obtain ⟨aux_sym_3123, d, on⟩ := S.aux_exists_lem_338 (ι := ι) ok hN
  obtain ⟨-, d', aux_sym_10396⟩ := S.aux_exists_lem_338 (ι := ι') ok hN'
  exact eq_zero_of_finset_lem_24 (aux_lem_23406 h _ _ d d') aux_sym_3123 on aux_sym_10396

variable [NeZero p]

omit hU hI in
private theorem of_zmod_lem_25 {m n : ℕ} (hm : m < n) {L : aux_sym_1797 → ZMod (p ^ n)}
    (hL : AuxNs2909 fun ω (_ : Unit) => L ω) {i : Fin n} (hi : (i : ℕ) ≤ m) :
    S.G (aux_sym_9676 U) (m + 1) (i + 1) (aux_sym_27 p (m + 1) ∘ L) =
      S.aux_sym_113 (aux_sym_9676 U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.aux_lem_3686 ok.pf hL, ← S.aux_eq_lem_2411 (Nat.succ_le_succ hi) hm]

theorem aux_sym_97 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ)
    (E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)) (hj : ∀ β, j β < n) (hE : AuxNs2909 fun ω α => E α ω) :
    Nonempty (AuxNs338 (S.aux_sym_113 (aux_sym_9676 U) n) (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) j E) := by
  obtain ⟨ι, g, sep, hg⟩ := aux_lem_24768 hj hE
  choose Ω X φ hφ e using fun β => S.aux_eq_lem_5389 hU hI ok (j β) (ι β)
  have move : ∀ β N, AuxNs3625 N → aux_sym_3844.aux_decl_926 ((W.act.hom g).comp (φ β)) ((hφ β).comp (W.fld_1840 g) Unit)
      ((X β).ζ N) = g • S.aux_sym_10683 (aux_sym_9676 U) lam (ι β) N := fun β N hN => by rw [← e β N hN]; rfl
  have aux_sym_9077 : ∀ β, aux_decl_574 g (aux_sym_4243 (ι β) (aux_sym_253 1 : aux_sym_7019 p (j β))) = aux_sym_27 p (j β + 1) ∘ E (β, true) :=
    fun β => by rw [aux_sym_4243, finsupp_eq_lem_8]; exact hg β true
  refine ⟨⟨Ω, X, fun β => (W.act.hom g).comp (φ β), fun β => (hφ β).comp (W.fld_1840 g),
    fun β β' N N' ne hN hN' => ?_, fun β y i hi => ?_, fun β i hi => ?_⟩⟩
  · rw [move β N hN, move β' N' hN', aux_sym_5245]
    exact S.aux_eq_zero_lem_690 ok (fun l l' h => ne (sep β β' l l' h)) hN hN'
  · rw [move β _ (.inl (aux_lem_21026 _ _)), S.aux_lem_17748 ok _ g (of_zmod_lem_17 _) (Nat.succ_le_succ hi),
      ← S.of_zmod_lem_25 ok (hj β) (of_zmod_lem_224 hE β y) hi]
    refine congrArg _ (funext fun ω => ?_)
    have h0 := congrFun (hg β false) ω
    have h1 := congrFun (hg β true) ω
    simp only [aux_sym_4243, aux_lem_32335, aux_eq_lem_4425, finsupp_eq_lem_8, aux_decl_574, Function.comp_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Bool.toNat_false, Bool.toNat_true] at h0 h1 ⊢
    rw [aux_sym_3771 (hj β), aux_sym_6601 (hj β), h0, h1]
  · rw [move β _ (.inl (aux_lem_21026 _ _)), S.aux_lem_17748 ok _ g aux_lem_16165 (Nat.succ_le_succ hi), aux_sym_9077]
    exact S.of_zmod_lem_25 ok (hj β) (aux_lem_27515 hE β) hi

theorem exact (n : ℕ) : AuxNs124 (S.aux_sym_113 (aux_sym_9676 U) n) (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) :=
  ⟨ok.pos, ⟨_, _, S.aux_sym_9699 ok.pf ok.le⟩, fun _ a hE => S.of_nnreal_lem_408 ok.pf hE a,
    fun j E hj hE => S.aux_sym_97 hU hI ok j E hj hE⟩

end aux_sym_10109
end aux_sym_4249.AuxNs4096
