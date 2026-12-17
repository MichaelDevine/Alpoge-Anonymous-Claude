import Proofs.Finset.FinsetListSum2
import Proofs.Finset.FinsetCardListIff2
import Proofs.Finset.NnrealFinsetCardLe12
import Proofs.Prime.PrimeListSumLe

noncomputable section

namespace aux_sym_4781.AuxNs2484
open aux_sym_4249 aux_sym_5167
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

section aux_sym_8238

variable {α β : Type}

private theorem aux_eq_lem_11350 (g : α → β) (x y : aux_sym_7815 α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

private theorem aux_eq_lem_2914 (g : α → β) (x y : aux_sym_7815 α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

private theorem aux_eq_lem_15435 (g : α → β) (a : α) : (aux_sym_7815.atom a).map g = aux_sym_7815.atom (g a) := rfl

private theorem eq_of_list_lem_82 (g : α → β) (x₀ : aux_sym_7815 α) (l : List (aux_sym_7815 α)) :
    (aux_sym_7815.listDef_6 x₀ l).map g = aux_sym_7815.listDef_6 (x₀.map g) (l.map (aux_sym_7815.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (aux_sym_7815.inf (y.map g)) ih

private theorem eq_of_list_lem_48 (g : α → β) (x₀ : aux_sym_7815 α) (l : List (aux_sym_7815 α)) :
    (aux_sym_7815.listDef_3 x₀ l).map g = aux_sym_7815.listDef_3 (x₀.map g) (l.map (aux_sym_7815.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (aux_sym_7815.sup (y.map g)) ih

private theorem aux_eq_lem_8320 {γ : Type} (g : α → aux_sym_7815 β) (h : β → γ) (x : aux_sym_7815 α) :
    (x.aux_decl_5 g).map h = x.aux_decl_5 fun a => (g a).map h :=
  aux_sym_7815.aux_eq_lem_7270 _ _ _

end aux_sym_8238

section AuxStruct286

variable {ι : Type} {dep : ι → ℕ} (s : AuxStruct286) {V V' : Type} [Zero V] [Zero V'] (f : V → V')
  (hf : f 0 = 0)
include hf

private theorem aux_eq_lem_12769 (a : G.AuxNs470 dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.AuxNs470 dep V') := by
  unfold G.AuxNs470.map
  rw [ha, hf]

variable [Fintype ι] [DecidableEq ι]

private theorem aux_eq_lem_1405 :
    (G.AuxStruct286.M dep s (V := V)).map (G.AuxNs470.map f) = G.AuxStruct286.M dep s (V := V') := by
  have h_step_14885 : ∀ b, (G.AuxStruct286.aux_sym_1920 dep s b : aux_sym_7815 (G.AuxNs470 dep V)).map (G.AuxNs470.map f) =
      G.AuxStruct286.aux_sym_1920 dep s b := fun b =>
    congrArg₂ aux_sym_7815.inf (congrArg aux_sym_7815.atom (aux_eq_lem_12769 f hf _ rfl))
      (congrArg aux_sym_7815.atom (aux_eq_lem_12769 f hf _ rfl))
  unfold G.AuxStruct286.M
  generalize (Finset.univ : Finset (G.aux_sym_788 dep)).toList = L
  cases L with
  | nil => exact congrArg aux_sym_7815.atom (aux_eq_lem_12769 f hf _ rfl)
  | cons b l =>
    rw [eq_of_list_lem_82, h_step_14885, List.map_map,
      show aux_sym_7815.map (G.AuxNs470.map f) ∘ G.AuxStruct286.aux_sym_1920 dep s = G.AuxStruct286.aux_sym_1920 dep s from funext h_step_14885]

private theorem aux_eq_lem_13529 :
    (G.AuxStruct286.AuxStruct4 dep s (V := V)).map (G.AuxNs470.map f) = G.AuxStruct286.AuxStruct4 dep s (V := V') := by
  unfold G.AuxStruct286.AuxStruct4
  rw [aux_eq_lem_11350, aux_eq_lem_1405 s f hf, eq_of_list_lem_48, List.map_map, aux_eq_lem_15435,
    aux_eq_lem_12769 f hf _ rfl]
  congr 2
  exact List.map_congr_left fun b _ => congrArg aux_sym_7815.atom (aux_eq_lem_12769 f hf _ rfl)

private theorem aux_eq_lem_13117 {W : Type} (g : W → V) (a : aux_sym_5167.AuxNs4792 ι W) :
    (G.AuxStruct286.S dep s (G.auxDef_14061 g a)).map (G.AuxNs470.map f) = G.AuxStruct286.S dep s (G.auxDef_14061 (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.auxDef_14061, G.AuxStruct286.S]
    rw [aux_eq_lem_2914, aux_eq_lem_11350, aux_eq_lem_1405 s f hf, aux_eq_lem_13529 s f hf, aux_eq_lem_15435]
    rfl
  | c ω γ =>
    simp only [G.auxDef_14061, G.AuxStruct286.S]
    rw [aux_eq_lem_2914, aux_eq_lem_11350, aux_eq_lem_1405 s f hf, aux_eq_lem_13529 s f hf, aux_eq_lem_15435,
      aux_eq_lem_12769 f hf _ rfl]
    rfl

end AuxStruct286

theorem zmod_eval_of_prime_lem (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs1028.AuxNs5297 W T.n) (σ : ℝ)
    (E : G.AuxStruct196 T.dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) (b : Bool) (x : aux_sym_7815 (aux_sym_5167.AuxNs4792
        T.ι T.V)) :
    G.aux_sym_7206 s ζ E σ y' x =
      ((auxDef_2052 T s b x).map
        (G.AuxNs470.map
            fun v : auxDef_2091 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval
        (G.aux_sym_7011 ζ E σ) := by
  unfold G.aux_sym_7206 auxDef_2052
  rw [aux_eq_lem_8320]
  refine congrArg (aux_sym_7815.eval _) (congrArg (fun F => aux_sym_7815.aux_decl_5 F x) (funext fun a => ?_))
  exact (aux_eq_lem_13117 s (fun v : auxDef_2091 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))
    (funext hy') (fun v => ((v, b) : auxDef_2091 T)) a).symm

theorem aux_lem_24803 (T : aux_sym_5167.AuxNs4834) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ)
    (e : T.V → T.ι → ℕ) (p : ℕ) (y' : T.V → T.ι → ℤ) (hT : T.AuxNs406) (hV :
        aux_sym_5167.E.LogStruct3 T Q J q y e)
    (hy' : ∀ v, aux_sym_5167.E.auxDef_1642 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) (l : T.ι) :
    ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0 := by
  have h := hy' T.o l
  rw [hV.zero, hV.small T.o hT.zero] at h
  simp only [Pi.zero_apply, pow_zero, one_mul] at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact Int.modEq_zero_iff_dvd.1 h

private theorem aux_lem_11553 : sumDef_76 :=
  aux_lem_3616 aux_lem_13064 aux_lem_24078 aux_lem_7430 aux_lem_15161
    aux_lem_10638

private theorem AuxNs1676.le_of_zmod_prime_lem_2 {T : aux_sym_5167.AuxNs4834} {s : AuxStruct286} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : AuxNs1676 T s m dp w ε) (h : AuxNs756 T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p}
    (ζ : AuxNs1028.AuxNs5297 W T.n) (σ : ℝ) (E : G.AuxStruct196 T.dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_step_23599 : L.primeDef_155 T (listDef_38 T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)) (h₁ : auxDef_2052 T s b u ∈ listDef_38 T s)
    (h₂ : auxDef_2052 T s b u ⊓ auxDef_2052 T s b' u' ∈ listDef_38 T s) :
    |AuxStruct315.rel (L.evalDef_33 T b u) (L.evalDef_33 T b' u') -
        AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' u) (G.aux_sym_7206 s ζ E σ y' u')| ≤ 2 * (w * ε) := by
  have aux_sym_2965 : ∀ x ∈ listDef_38 T s, (aux_decl_877 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ((aux_lem_11553 T s m h).1 x hx).2.trans hw)
      hε
  rw [zmod_eval_of_prime_lem T s p W ζ σ E y' hy' b u,
    zmod_eval_of_prime_lem T s p W ζ σ E y' hy' b' u', two_mul]
  exact aux_le_lem_4358 _ _ _ _ _ _ ((h_step_23599 _ h₁).trans (aux_sym_2965 _ h₁)) ((h_step_23599 _ h₂).trans (aux_sym_2965 _ h₂))

theorem AuxNs1676.le_of_zmod_prime_lem_3 {T : aux_sym_5167.AuxNs4834} {s : AuxStruct286} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : AuxNs1676 T s m dp w ε) (h : AuxNs756 T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p)
    (ζ : AuxNs1028.AuxNs5297 W T.n) (σ : ℝ) (E : G.AuxStruct196 T.dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_step_23599 : L.primeDef_155 T (listDef_38 T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (r : aux_sym_5167.AuxNs441 T.ι T.V) (hr : r ∈ T.rules) :
    |AuxStruct315.rel (L.evalDef_33 T true r.S) (L.evalDef_33 T false (r.K T.o)) -
        AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε)
            ∧
      ∀ f ∈ r.pl, |AuxStruct315.rel (L.evalDef_33 T true r.S) (L.evalDef_33 T false f.P) -
          AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
        |AuxStruct315.rel (L.evalDef_33 T true r.S) (L.evalDef_33 T true (.atom (.t r.z {f.ϖ} r.θ))) -
          AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤
          2 * (w * ε) := by
  have hmem := (aux_lem_11553 T s m h).2.2 r hr
  have key := L.le_of_zmod_prime_lem_2 h hε hw ζ σ E y' hy' h_step_23599
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end aux_sym_4781.AuxNs2484
